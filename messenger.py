#!/usr/bin/env python3
"""Private Messenger: decentralised, zero-storage P2P messenger (rendezvous server + embedded web client).

The server is deliberately tiny. It only
  * serves the web client (a PWA) to browsers,
  * lets key-holders announce "I'm online" and relays WebRTC connection setup between them,
  * creates guest meeting rooms and relays connection setup inside them,
  * optionally tells browsers about a STUN/TURN server (TURN itself is run separately, e.g. coturn).
It stores no messages, contacts, files, history or logs. Online status and rooms live in RAM only.

Everything the user owns (keys, contacts, history, settings) lives in the browser, encrypted with a
passphrase-derived key. Calls are meeting rooms: two contacts who want to talk open a room.

    pip install fastapi 'uvicorn[standard]' cryptography
    python3 messenger.py -p 8443                      # self-signed TLS, fine for LAN/testing
    python3 messenger.py -p 8080 --no-tls             # behind a reverse proxy that terminates TLS
    python3 messenger.py --cert c.pem --key k.pem     # your own certificate

TURN relay for peers behind strict NATs (run coturn yourself):
    --turn-rest 'turn:host:3478,SHARED_SECRET'   per-user expiring credentials (coturn use-auth-secret)
    --turn      'turn:host:3478,user,password'   static credentials
"""
import argparse
import asyncio
import atexit
import base64
import collections
import contextlib
import datetime
import faulthandler
import hashlib
import hmac
import ipaddress
import json
import logging
import logging.handlers
import os
import platform
import re
import secrets
import shutil
import signal
import socket
import struct
import sys
import tempfile
import threading
import time
import traceback
import urllib.error
import urllib.request
import zlib
from urllib.parse import urlparse

try:
    import uvicorn
    from cryptography import x509
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import ec
    from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature, encode_dss_signature
    from cryptography.x509.oid import NameOID
    from fastapi import FastAPI, Request, WebSocket, WebSocketDisconnect
    from fastapi.responses import HTMLResponse, JSONResponse, PlainTextResponse, Response
except ImportError as exc:  # pragma: no cover
    sys.exit(f"Missing dependency ({exc.name}). Run: pip install fastapi 'uvicorn[standard]' cryptography")

try:
    import websockets  # noqa: F401
except ImportError:
    try:
        import wsproto  # noqa: F401
    except ImportError:
        sys.exit("No WebSocket library installed. Run: pip install websockets")

VERSION = "1"
BUILD = "2026-12-18.2"   # shown in the page, the logs and the handshake: a mismatch means an old page is still open somewhere
MAX_PEERS = 6              # meeting rooms are a full mesh: every guest sends media to every other guest
MAX_ROOMS = 200            # rooms alive at once
MAX_ROOMS_PER_USER = 10
EMPTY_ROOM_TTL = 600       # seconds a never-joined room survives
USED_ROOM_GRACE = 60       # a room that had people closes this many seconds after the last one leaves
MAX_BLOB = 16384           # largest opaque offline-queue item the server accepts
MAX_QUEUED_TOTAL = 20000   # all queued items together, so a flood cannot exhaust RAM
QUEUE_TTL = 7 * 24 * 3600  # undelivered items are dropped after a week
MAX_PUSH_SUBS = 5000       # push endpoints held in RAM
WAKE_GAP = 20              # at most one wake-up push per sender->recipient pair in this many seconds
# Only the push services browsers really use may be contacted (stops the server being used to call arbitrary URLs)
PUSH_HOSTS = ("googleapis.com", "mozilla.com", "mozaws.net", "push.apple.com", "notify.windows.com")
MAX_WATCH = 500            # contacts one client may ask presence for
TURN_CRED_TTL = 24 * 3600
ID_RE = re.compile(r"[0-9a-f]{32}")
ROOM_RE = re.compile(r"[A-Za-z0-9_-]{16,64}")

# QR code generator (MIT licence, (c) 2009 Kazuhiko Arase, https://github.com/kazuhikoarase/qrcode-generator), comments stripped.
# Embedded so the page needs nothing from the network. 'QR code' is a registered trademark of DENSO WAVE INCORPORATED.
QR_JS = r'''
var qrcode = function() {
  var qrcode = function(typeNumber, errorCorrectionLevel) {
    var PAD0 = 0xEC;
    var PAD1 = 0x11;
    var _typeNumber = typeNumber;
    var _errorCorrectionLevel = QRErrorCorrectionLevel[errorCorrectionLevel];
    var _modules = null;
    var _moduleCount = 0;
    var _dataCache = null;
    var _dataList = [];
    var _this = {};
    var makeImpl = function(test, maskPattern) {
      _moduleCount = _typeNumber * 4 + 17;
      _modules = function(moduleCount) {
        var modules = new Array(moduleCount);
        for (var row = 0; row < moduleCount; row += 1) {
          modules[row] = new Array(moduleCount);
          for (var col = 0; col < moduleCount; col += 1) {
            modules[row][col] = null;
          }
        }
        return modules;
      }(_moduleCount);
      setupPositionProbePattern(0, 0);
      setupPositionProbePattern(_moduleCount - 7, 0);
      setupPositionProbePattern(0, _moduleCount - 7);
      setupPositionAdjustPattern();
      setupTimingPattern();
      setupTypeInfo(test, maskPattern);
      if (_typeNumber >= 7) {
        setupTypeNumber(test);
      }
      if (_dataCache == null) {
        _dataCache = createData(_typeNumber, _errorCorrectionLevel, _dataList);
      }
      mapData(_dataCache, maskPattern);
    };
    var setupPositionProbePattern = function(row, col) {
      for (var r = -1; r <= 7; r += 1) {
        if (row + r <= -1 || _moduleCount <= row + r) continue;
        for (var c = -1; c <= 7; c += 1) {
          if (col + c <= -1 || _moduleCount <= col + c) continue;
          if ( (0 <= r && r <= 6 && (c == 0 || c == 6) )
              || (0 <= c && c <= 6 && (r == 0 || r == 6) )
              || (2 <= r && r <= 4 && 2 <= c && c <= 4) ) {
            _modules[row + r][col + c] = true;
          } else {
            _modules[row + r][col + c] = false;
          }
        }
      }
    };
    var getBestMaskPattern = function() {
      var minLostPoint = 0;
      var pattern = 0;
      for (var i = 0; i < 8; i += 1) {
        makeImpl(true, i);
        var lostPoint = QRUtil.getLostPoint(_this);
        if (i == 0 || minLostPoint > lostPoint) {
          minLostPoint = lostPoint;
          pattern = i;
        }
      }
      return pattern;
    };
    var setupTimingPattern = function() {
      for (var r = 8; r < _moduleCount - 8; r += 1) {
        if (_modules[r][6] != null) {
          continue;
        }
        _modules[r][6] = (r % 2 == 0);
      }
      for (var c = 8; c < _moduleCount - 8; c += 1) {
        if (_modules[6][c] != null) {
          continue;
        }
        _modules[6][c] = (c % 2 == 0);
      }
    };
    var setupPositionAdjustPattern = function() {
      var pos = QRUtil.getPatternPosition(_typeNumber);
      for (var i = 0; i < pos.length; i += 1) {
        for (var j = 0; j < pos.length; j += 1) {
          var row = pos[i];
          var col = pos[j];
          if (_modules[row][col] != null) {
            continue;
          }
          for (var r = -2; r <= 2; r += 1) {
            for (var c = -2; c <= 2; c += 1) {
              if (r == -2 || r == 2 || c == -2 || c == 2
                  || (r == 0 && c == 0) ) {
                _modules[row + r][col + c] = true;
              } else {
                _modules[row + r][col + c] = false;
              }
            }
          }
        }
      }
    };
    var setupTypeNumber = function(test) {
      var bits = QRUtil.getBCHTypeNumber(_typeNumber);
      for (var i = 0; i < 18; i += 1) {
        var mod = (!test && ( (bits >> i) & 1) == 1);
        _modules[Math.floor(i / 3)][i % 3 + _moduleCount - 8 - 3] = mod;
      }
      for (var i = 0; i < 18; i += 1) {
        var mod = (!test && ( (bits >> i) & 1) == 1);
        _modules[i % 3 + _moduleCount - 8 - 3][Math.floor(i / 3)] = mod;
      }
    };
    var setupTypeInfo = function(test, maskPattern) {
      var data = (_errorCorrectionLevel << 3) | maskPattern;
      var bits = QRUtil.getBCHTypeInfo(data);
      for (var i = 0; i < 15; i += 1) {
        var mod = (!test && ( (bits >> i) & 1) == 1);
        if (i < 6) {
          _modules[i][8] = mod;
        } else if (i < 8) {
          _modules[i + 1][8] = mod;
        } else {
          _modules[_moduleCount - 15 + i][8] = mod;
        }
      }
      for (var i = 0; i < 15; i += 1) {
        var mod = (!test && ( (bits >> i) & 1) == 1);
        if (i < 8) {
          _modules[8][_moduleCount - i - 1] = mod;
        } else if (i < 9) {
          _modules[8][15 - i - 1 + 1] = mod;
        } else {
          _modules[8][15 - i - 1] = mod;
        }
      }
      _modules[_moduleCount - 8][8] = (!test);
    };
    var mapData = function(data, maskPattern) {
      var inc = -1;
      var row = _moduleCount - 1;
      var bitIndex = 7;
      var byteIndex = 0;
      var maskFunc = QRUtil.getMaskFunction(maskPattern);
      for (var col = _moduleCount - 1; col > 0; col -= 2) {
        if (col == 6) col -= 1;
        while (true) {
          for (var c = 0; c < 2; c += 1) {
            if (_modules[row][col - c] == null) {
              var dark = false;
              if (byteIndex < data.length) {
                dark = ( ( (data[byteIndex] >>> bitIndex) & 1) == 1);
              }
              var mask = maskFunc(row, col - c);
              if (mask) {
                dark = !dark;
              }
              _modules[row][col - c] = dark;
              bitIndex -= 1;
              if (bitIndex == -1) {
                byteIndex += 1;
                bitIndex = 7;
              }
            }
          }
          row += inc;
          if (row < 0 || _moduleCount <= row) {
            row -= inc;
            inc = -inc;
            break;
          }
        }
      }
    };
    var createBytes = function(buffer, rsBlocks) {
      var offset = 0;
      var maxDcCount = 0;
      var maxEcCount = 0;
      var dcdata = new Array(rsBlocks.length);
      var ecdata = new Array(rsBlocks.length);
      for (var r = 0; r < rsBlocks.length; r += 1) {
        var dcCount = rsBlocks[r].dataCount;
        var ecCount = rsBlocks[r].totalCount - dcCount;
        maxDcCount = Math.max(maxDcCount, dcCount);
        maxEcCount = Math.max(maxEcCount, ecCount);
        dcdata[r] = new Array(dcCount);
        for (var i = 0; i < dcdata[r].length; i += 1) {
          dcdata[r][i] = 0xff & buffer.getBuffer()[i + offset];
        }
        offset += dcCount;
        var rsPoly = QRUtil.getErrorCorrectPolynomial(ecCount);
        var rawPoly = qrPolynomial(dcdata[r], rsPoly.getLength() - 1);
        var modPoly = rawPoly.mod(rsPoly);
        ecdata[r] = new Array(rsPoly.getLength() - 1);
        for (var i = 0; i < ecdata[r].length; i += 1) {
          var modIndex = i + modPoly.getLength() - ecdata[r].length;
          ecdata[r][i] = (modIndex >= 0)? modPoly.getAt(modIndex) : 0;
        }
      }
      var totalCodeCount = 0;
      for (var i = 0; i < rsBlocks.length; i += 1) {
        totalCodeCount += rsBlocks[i].totalCount;
      }
      var data = new Array(totalCodeCount);
      var index = 0;
      for (var i = 0; i < maxDcCount; i += 1) {
        for (var r = 0; r < rsBlocks.length; r += 1) {
          if (i < dcdata[r].length) {
            data[index] = dcdata[r][i];
            index += 1;
          }
        }
      }
      for (var i = 0; i < maxEcCount; i += 1) {
        for (var r = 0; r < rsBlocks.length; r += 1) {
          if (i < ecdata[r].length) {
            data[index] = ecdata[r][i];
            index += 1;
          }
        }
      }
      return data;
    };
    var createData = function(typeNumber, errorCorrectionLevel, dataList) {
      var rsBlocks = QRRSBlock.getRSBlocks(typeNumber, errorCorrectionLevel);
      var buffer = qrBitBuffer();
      for (var i = 0; i < dataList.length; i += 1) {
        var data = dataList[i];
        buffer.put(data.getMode(), 4);
        buffer.put(data.getLength(), QRUtil.getLengthInBits(data.getMode(), typeNumber) );
        data.write(buffer);
      }
      var totalDataCount = 0;
      for (var i = 0; i < rsBlocks.length; i += 1) {
        totalDataCount += rsBlocks[i].dataCount;
      }
      if (buffer.getLengthInBits() > totalDataCount * 8) {
        throw 'code length overflow. ('
          + buffer.getLengthInBits()
          + '>'
          + totalDataCount * 8
          + ')';
      }
      if (buffer.getLengthInBits() + 4 <= totalDataCount * 8) {
        buffer.put(0, 4);
      }
      while (buffer.getLengthInBits() % 8 != 0) {
        buffer.putBit(false);
      }
      while (true) {
        if (buffer.getLengthInBits() >= totalDataCount * 8) {
          break;
        }
        buffer.put(PAD0, 8);
        if (buffer.getLengthInBits() >= totalDataCount * 8) {
          break;
        }
        buffer.put(PAD1, 8);
      }
      return createBytes(buffer, rsBlocks);
    };
    _this.addData = function(data, mode) {
      mode = mode || 'Byte';
      var newData = null;
      switch(mode) {
      case 'Numeric' :
        newData = qrNumber(data);
        break;
      case 'Alphanumeric' :
        newData = qrAlphaNum(data);
        break;
      case 'Byte' :
        newData = qr8BitByte(data);
        break;
      case 'Kanji' :
        newData = qrKanji(data);
        break;
      default :
        throw 'mode:' + mode;
      }
      _dataList.push(newData);
      _dataCache = null;
    };
    _this.isDark = function(row, col) {
      if (row < 0 || _moduleCount <= row || col < 0 || _moduleCount <= col) {
        throw row + ',' + col;
      }
      return _modules[row][col];
    };
    _this.getModuleCount = function() {
      return _moduleCount;
    };
    _this.make = function() {
      if (_typeNumber < 1) {
        var typeNumber = 1;
        for (; typeNumber < 40; typeNumber++) {
          var rsBlocks = QRRSBlock.getRSBlocks(typeNumber, _errorCorrectionLevel);
          var buffer = qrBitBuffer();
          for (var i = 0; i < _dataList.length; i++) {
            var data = _dataList[i];
            buffer.put(data.getMode(), 4);
            buffer.put(data.getLength(), QRUtil.getLengthInBits(data.getMode(), typeNumber) );
            data.write(buffer);
          }
          var totalDataCount = 0;
          for (var i = 0; i < rsBlocks.length; i++) {
            totalDataCount += rsBlocks[i].dataCount;
          }
          if (buffer.getLengthInBits() <= totalDataCount * 8) {
            break;
          }
        }
        _typeNumber = typeNumber;
      }
      makeImpl(false, getBestMaskPattern() );
    };
    _this.createTableTag = function(cellSize, margin) {
      cellSize = cellSize || 2;
      margin = (typeof margin == 'undefined')? cellSize * 4 : margin;
      var qrHtml = '';
      qrHtml += '<table style="';
      qrHtml += ' border-width: 0px; border-style: none;';
      qrHtml += ' border-collapse: collapse;';
      qrHtml += ' padding: 0px; margin: ' + margin + 'px;';
      qrHtml += '">';
      qrHtml += '<tbody>';
      for (var r = 0; r < _this.getModuleCount(); r += 1) {
        qrHtml += '<tr>';
        for (var c = 0; c < _this.getModuleCount(); c += 1) {
          qrHtml += '<td style="';
          qrHtml += ' border-width: 0px; border-style: none;';
          qrHtml += ' border-collapse: collapse;';
          qrHtml += ' padding: 0px; margin: 0px;';
          qrHtml += ' width: ' + cellSize + 'px;';
          qrHtml += ' height: ' + cellSize + 'px;';
          qrHtml += ' background-color: ';
          qrHtml += _this.isDark(r, c)? '#000000' : '#ffffff';
          qrHtml += ';';
          qrHtml += '"/>';
        }
        qrHtml += '</tr>';
      }
      qrHtml += '</tbody>';
      qrHtml += '</table>';
      return qrHtml;
    };
    _this.createSvgTag = function(cellSize, margin, alt, title) {
      var opts = {};
      if (typeof arguments[0] == 'object') {
        opts = arguments[0];
        cellSize = opts.cellSize;
        margin = opts.margin;
        alt = opts.alt;
        title = opts.title;
      }
      cellSize = cellSize || 2;
      margin = (typeof margin == 'undefined')? cellSize * 4 : margin;
      alt = (typeof alt === 'string') ? {text: alt} : alt || {};
      alt.text = alt.text || null;
      alt.id = (alt.text) ? alt.id || 'qrcode-description' : null;
      title = (typeof title === 'string') ? {text: title} : title || {};
      title.text = title.text || null;
      title.id = (title.text) ? title.id || 'qrcode-title' : null;
      var size = _this.getModuleCount() * cellSize + margin * 2;
      var c, mc, r, mr, qrSvg='', rect;
      rect = 'l' + cellSize + ',0 0,' + cellSize +
        ' -' + cellSize + ',0 0,-' + cellSize + 'z ';
      qrSvg += '<svg version="1.1" xmlns="http://www.w3.org/2000/svg"';
      qrSvg += !opts.scalable ? ' width="' + size + 'px" height="' + size + 'px"' : '';
      qrSvg += ' viewBox="0 0 ' + size + ' ' + size + '" ';
      qrSvg += ' preserveAspectRatio="xMinYMin meet"';
      qrSvg += (title.text || alt.text) ? ' role="img" aria-labelledby="' +
          escapeXml([title.id, alt.id].join(' ').trim() ) + '"' : '';
      qrSvg += '>';
      qrSvg += (title.text) ? '<title id="' + escapeXml(title.id) + '">' +
          escapeXml(title.text) + '</title>' : '';
      qrSvg += (alt.text) ? '<description id="' + escapeXml(alt.id) + '">' +
          escapeXml(alt.text) + '</description>' : '';
      qrSvg += '<rect width="100%" height="100%" fill="white" cx="0" cy="0"/>';
      qrSvg += '<path d="';
      for (r = 0; r < _this.getModuleCount(); r += 1) {
        mr = r * cellSize + margin;
        for (c = 0; c < _this.getModuleCount(); c += 1) {
          if (_this.isDark(r, c) ) {
            mc = c*cellSize+margin;
            qrSvg += 'M' + mc + ',' + mr + rect;
          }
        }
      }
      qrSvg += '" stroke="transparent" fill="black"/>';
      qrSvg += '</svg>';
      return qrSvg;
    };
    _this.createDataURL = function(cellSize, margin) {
      cellSize = cellSize || 2;
      margin = (typeof margin == 'undefined')? cellSize * 4 : margin;
      var size = _this.getModuleCount() * cellSize + margin * 2;
      var min = margin;
      var max = size - margin;
      return createDataURL(size, size, function(x, y) {
        if (min <= x && x < max && min <= y && y < max) {
          var c = Math.floor( (x - min) / cellSize);
          var r = Math.floor( (y - min) / cellSize);
          return _this.isDark(r, c)? 0 : 1;
        } else {
          return 1;
        }
      } );
    };
    _this.createImgTag = function(cellSize, margin, alt) {
      cellSize = cellSize || 2;
      margin = (typeof margin == 'undefined')? cellSize * 4 : margin;
      var size = _this.getModuleCount() * cellSize + margin * 2;
      var img = '';
      img += '<img';
      img += '\u0020src="';
      img += _this.createDataURL(cellSize, margin);
      img += '"';
      img += '\u0020width="';
      img += size;
      img += '"';
      img += '\u0020height="';
      img += size;
      img += '"';
      if (alt) {
        img += '\u0020alt="';
        img += escapeXml(alt);
        img += '"';
      }
      img += '/>';
      return img;
    };
    var escapeXml = function(s) {
      var escaped = '';
      for (var i = 0; i < s.length; i += 1) {
        var c = s.charAt(i);
        switch(c) {
        case '<': escaped += '&lt;'; break;
        case '>': escaped += '&gt;'; break;
        case '&': escaped += '&amp;'; break;
        case '"': escaped += '&quot;'; break;
        default : escaped += c; break;
        }
      }
      return escaped;
    };
    var _createHalfASCII = function(margin) {
      var cellSize = 1;
      margin = (typeof margin == 'undefined')? cellSize * 2 : margin;
      var size = _this.getModuleCount() * cellSize + margin * 2;
      var min = margin;
      var max = size - margin;
      var y, x, r1, r2, p;
      var blocks = {
        '██': '█',
        '█ ': '▀',
        ' █': '▄',
        '  ': ' '
      };
      var blocksLastLineNoMargin = {
        '██': '▀',
        '█ ': '▀',
        ' █': ' ',
        '  ': ' '
      };
      var ascii = '';
      for (y = 0; y < size; y += 2) {
        r1 = Math.floor((y - min) / cellSize);
        r2 = Math.floor((y + 1 - min) / cellSize);
        for (x = 0; x < size; x += 1) {
          p = '█';
          if (min <= x && x < max && min <= y && y < max && _this.isDark(r1, Math.floor((x - min) / cellSize))) {
            p = ' ';
          }
          if (min <= x && x < max && min <= y+1 && y+1 < max && _this.isDark(r2, Math.floor((x - min) / cellSize))) {
            p += ' ';
          }
          else {
            p += '█';
          }
          ascii += (margin < 1 && y+1 >= max) ? blocksLastLineNoMargin[p] : blocks[p];
        }
        ascii += '\n';
      }
      if (size % 2 && margin > 0) {
        return ascii.substring(0, ascii.length - size - 1) + Array(size+1).join('▀');
      }
      return ascii.substring(0, ascii.length-1);
    };
    _this.createASCII = function(cellSize, margin) {
      cellSize = cellSize || 1;
      if (cellSize < 2) {
        return _createHalfASCII(margin);
      }
      cellSize -= 1;
      margin = (typeof margin == 'undefined')? cellSize * 2 : margin;
      var size = _this.getModuleCount() * cellSize + margin * 2;
      var min = margin;
      var max = size - margin;
      var y, x, r, p;
      var white = Array(cellSize+1).join('██');
      var black = Array(cellSize+1).join('  ');
      var ascii = '';
      var line = '';
      for (y = 0; y < size; y += 1) {
        r = Math.floor( (y - min) / cellSize);
        line = '';
        for (x = 0; x < size; x += 1) {
          p = 1;
          if (min <= x && x < max && min <= y && y < max && _this.isDark(r, Math.floor((x - min) / cellSize))) {
            p = 0;
          }
          line += p ? white : black;
        }
        for (r = 0; r < cellSize; r += 1) {
          ascii += line + '\n';
        }
      }
      return ascii.substring(0, ascii.length-1);
    };
    _this.renderTo2dContext = function(context, cellSize) {
      cellSize = cellSize || 2;
      var length = _this.getModuleCount();
      for (var row = 0; row < length; row++) {
        for (var col = 0; col < length; col++) {
          context.fillStyle = _this.isDark(row, col) ? 'black' : 'white';
          context.fillRect(row * cellSize, col * cellSize, cellSize, cellSize);
        }
      }
    }
    return _this;
  };
  qrcode.stringToBytesFuncs = {
    'default' : function(s) {
      var bytes = [];
      for (var i = 0; i < s.length; i += 1) {
        var c = s.charCodeAt(i);
        bytes.push(c & 0xff);
      }
      return bytes;
    }
  };
  qrcode.stringToBytes = qrcode.stringToBytesFuncs['default'];
  qrcode.createStringToBytes = function(unicodeData, numChars) {
    var unicodeMap = function() {
      var bin = base64DecodeInputStream(unicodeData);
      var read = function() {
        var b = bin.read();
        if (b == -1) throw 'eof';
        return b;
      };
      var count = 0;
      var unicodeMap = {};
      while (true) {
        var b0 = bin.read();
        if (b0 == -1) break;
        var b1 = read();
        var b2 = read();
        var b3 = read();
        var k = String.fromCharCode( (b0 << 8) | b1);
        var v = (b2 << 8) | b3;
        unicodeMap[k] = v;
        count += 1;
      }
      if (count != numChars) {
        throw count + ' != ' + numChars;
      }
      return unicodeMap;
    }();
    var unknownChar = '?'.charCodeAt(0);
    return function(s) {
      var bytes = [];
      for (var i = 0; i < s.length; i += 1) {
        var c = s.charCodeAt(i);
        if (c < 128) {
          bytes.push(c);
        } else {
          var b = unicodeMap[s.charAt(i)];
          if (typeof b == 'number') {
            if ( (b & 0xff) == b) {
              bytes.push(b);
            } else {
              bytes.push(b >>> 8);
              bytes.push(b & 0xff);
            }
          } else {
            bytes.push(unknownChar);
          }
        }
      }
      return bytes;
    };
  };
  var QRMode = {
    MODE_NUMBER :    1 << 0,
    MODE_ALPHA_NUM : 1 << 1,
    MODE_8BIT_BYTE : 1 << 2,
    MODE_KANJI :     1 << 3
  };
  var QRErrorCorrectionLevel = {
    L : 1,
    M : 0,
    Q : 3,
    H : 2
  };
  var QRMaskPattern = {
    PATTERN000 : 0,
    PATTERN001 : 1,
    PATTERN010 : 2,
    PATTERN011 : 3,
    PATTERN100 : 4,
    PATTERN101 : 5,
    PATTERN110 : 6,
    PATTERN111 : 7
  };
  var QRUtil = function() {
    var PATTERN_POSITION_TABLE = [
      [],
      [6, 18],
      [6, 22],
      [6, 26],
      [6, 30],
      [6, 34],
      [6, 22, 38],
      [6, 24, 42],
      [6, 26, 46],
      [6, 28, 50],
      [6, 30, 54],
      [6, 32, 58],
      [6, 34, 62],
      [6, 26, 46, 66],
      [6, 26, 48, 70],
      [6, 26, 50, 74],
      [6, 30, 54, 78],
      [6, 30, 56, 82],
      [6, 30, 58, 86],
      [6, 34, 62, 90],
      [6, 28, 50, 72, 94],
      [6, 26, 50, 74, 98],
      [6, 30, 54, 78, 102],
      [6, 28, 54, 80, 106],
      [6, 32, 58, 84, 110],
      [6, 30, 58, 86, 114],
      [6, 34, 62, 90, 118],
      [6, 26, 50, 74, 98, 122],
      [6, 30, 54, 78, 102, 126],
      [6, 26, 52, 78, 104, 130],
      [6, 30, 56, 82, 108, 134],
      [6, 34, 60, 86, 112, 138],
      [6, 30, 58, 86, 114, 142],
      [6, 34, 62, 90, 118, 146],
      [6, 30, 54, 78, 102, 126, 150],
      [6, 24, 50, 76, 102, 128, 154],
      [6, 28, 54, 80, 106, 132, 158],
      [6, 32, 58, 84, 110, 136, 162],
      [6, 26, 54, 82, 110, 138, 166],
      [6, 30, 58, 86, 114, 142, 170]
    ];
    var G15 = (1 << 10) | (1 << 8) | (1 << 5) | (1 << 4) | (1 << 2) | (1 << 1) | (1 << 0);
    var G18 = (1 << 12) | (1 << 11) | (1 << 10) | (1 << 9) | (1 << 8) | (1 << 5) | (1 << 2) | (1 << 0);
    var G15_MASK = (1 << 14) | (1 << 12) | (1 << 10) | (1 << 4) | (1 << 1);
    var _this = {};
    var getBCHDigit = function(data) {
      var digit = 0;
      while (data != 0) {
        digit += 1;
        data >>>= 1;
      }
      return digit;
    };
    _this.getBCHTypeInfo = function(data) {
      var d = data << 10;
      while (getBCHDigit(d) - getBCHDigit(G15) >= 0) {
        d ^= (G15 << (getBCHDigit(d) - getBCHDigit(G15) ) );
      }
      return ( (data << 10) | d) ^ G15_MASK;
    };
    _this.getBCHTypeNumber = function(data) {
      var d = data << 12;
      while (getBCHDigit(d) - getBCHDigit(G18) >= 0) {
        d ^= (G18 << (getBCHDigit(d) - getBCHDigit(G18) ) );
      }
      return (data << 12) | d;
    };
    _this.getPatternPosition = function(typeNumber) {
      return PATTERN_POSITION_TABLE[typeNumber - 1];
    };
    _this.getMaskFunction = function(maskPattern) {
      switch (maskPattern) {
      case QRMaskPattern.PATTERN000 :
        return function(i, j) { return (i + j) % 2 == 0; };
      case QRMaskPattern.PATTERN001 :
        return function(i, j) { return i % 2 == 0; };
      case QRMaskPattern.PATTERN010 :
        return function(i, j) { return j % 3 == 0; };
      case QRMaskPattern.PATTERN011 :
        return function(i, j) { return (i + j) % 3 == 0; };
      case QRMaskPattern.PATTERN100 :
        return function(i, j) { return (Math.floor(i / 2) + Math.floor(j / 3) ) % 2 == 0; };
      case QRMaskPattern.PATTERN101 :
        return function(i, j) { return (i * j) % 2 + (i * j) % 3 == 0; };
      case QRMaskPattern.PATTERN110 :
        return function(i, j) { return ( (i * j) % 2 + (i * j) % 3) % 2 == 0; };
      case QRMaskPattern.PATTERN111 :
        return function(i, j) { return ( (i * j) % 3 + (i + j) % 2) % 2 == 0; };
      default :
        throw 'bad maskPattern:' + maskPattern;
      }
    };
    _this.getErrorCorrectPolynomial = function(errorCorrectLength) {
      var a = qrPolynomial([1], 0);
      for (var i = 0; i < errorCorrectLength; i += 1) {
        a = a.multiply(qrPolynomial([1, QRMath.gexp(i)], 0) );
      }
      return a;
    };
    _this.getLengthInBits = function(mode, type) {
      if (1 <= type && type < 10) {
        switch(mode) {
        case QRMode.MODE_NUMBER    : return 10;
        case QRMode.MODE_ALPHA_NUM : return 9;
        case QRMode.MODE_8BIT_BYTE : return 8;
        case QRMode.MODE_KANJI     : return 8;
        default :
          throw 'mode:' + mode;
        }
      } else if (type < 27) {
        switch(mode) {
        case QRMode.MODE_NUMBER    : return 12;
        case QRMode.MODE_ALPHA_NUM : return 11;
        case QRMode.MODE_8BIT_BYTE : return 16;
        case QRMode.MODE_KANJI     : return 10;
        default :
          throw 'mode:' + mode;
        }
      } else if (type < 41) {
        switch(mode) {
        case QRMode.MODE_NUMBER    : return 14;
        case QRMode.MODE_ALPHA_NUM : return 13;
        case QRMode.MODE_8BIT_BYTE : return 16;
        case QRMode.MODE_KANJI     : return 12;
        default :
          throw 'mode:' + mode;
        }
      } else {
        throw 'type:' + type;
      }
    };
    _this.getLostPoint = function(qrcode) {
      var moduleCount = qrcode.getModuleCount();
      var lostPoint = 0;
      for (var row = 0; row < moduleCount; row += 1) {
        for (var col = 0; col < moduleCount; col += 1) {
          var sameCount = 0;
          var dark = qrcode.isDark(row, col);
          for (var r = -1; r <= 1; r += 1) {
            if (row + r < 0 || moduleCount <= row + r) {
              continue;
            }
            for (var c = -1; c <= 1; c += 1) {
              if (col + c < 0 || moduleCount <= col + c) {
                continue;
              }
              if (r == 0 && c == 0) {
                continue;
              }
              if (dark == qrcode.isDark(row + r, col + c) ) {
                sameCount += 1;
              }
            }
          }
          if (sameCount > 5) {
            lostPoint += (3 + sameCount - 5);
          }
        }
      };
      for (var row = 0; row < moduleCount - 1; row += 1) {
        for (var col = 0; col < moduleCount - 1; col += 1) {
          var count = 0;
          if (qrcode.isDark(row, col) ) count += 1;
          if (qrcode.isDark(row + 1, col) ) count += 1;
          if (qrcode.isDark(row, col + 1) ) count += 1;
          if (qrcode.isDark(row + 1, col + 1) ) count += 1;
          if (count == 0 || count == 4) {
            lostPoint += 3;
          }
        }
      }
      for (var row = 0; row < moduleCount; row += 1) {
        for (var col = 0; col < moduleCount - 6; col += 1) {
          if (qrcode.isDark(row, col)
              && !qrcode.isDark(row, col + 1)
              &&  qrcode.isDark(row, col + 2)
              &&  qrcode.isDark(row, col + 3)
              &&  qrcode.isDark(row, col + 4)
              && !qrcode.isDark(row, col + 5)
              &&  qrcode.isDark(row, col + 6) ) {
            lostPoint += 40;
          }
        }
      }
      for (var col = 0; col < moduleCount; col += 1) {
        for (var row = 0; row < moduleCount - 6; row += 1) {
          if (qrcode.isDark(row, col)
              && !qrcode.isDark(row + 1, col)
              &&  qrcode.isDark(row + 2, col)
              &&  qrcode.isDark(row + 3, col)
              &&  qrcode.isDark(row + 4, col)
              && !qrcode.isDark(row + 5, col)
              &&  qrcode.isDark(row + 6, col) ) {
            lostPoint += 40;
          }
        }
      }
      var darkCount = 0;
      for (var col = 0; col < moduleCount; col += 1) {
        for (var row = 0; row < moduleCount; row += 1) {
          if (qrcode.isDark(row, col) ) {
            darkCount += 1;
          }
        }
      }
      var ratio = Math.abs(100 * darkCount / moduleCount / moduleCount - 50) / 5;
      lostPoint += ratio * 10;
      return lostPoint;
    };
    return _this;
  }();
  var QRMath = function() {
    var EXP_TABLE = new Array(256);
    var LOG_TABLE = new Array(256);
    for (var i = 0; i < 8; i += 1) {
      EXP_TABLE[i] = 1 << i;
    }
    for (var i = 8; i < 256; i += 1) {
      EXP_TABLE[i] = EXP_TABLE[i - 4]
        ^ EXP_TABLE[i - 5]
        ^ EXP_TABLE[i - 6]
        ^ EXP_TABLE[i - 8];
    }
    for (var i = 0; i < 255; i += 1) {
      LOG_TABLE[EXP_TABLE[i] ] = i;
    }
    var _this = {};
    _this.glog = function(n) {
      if (n < 1) {
        throw 'glog(' + n + ')';
      }
      return LOG_TABLE[n];
    };
    _this.gexp = function(n) {
      while (n < 0) {
        n += 255;
      }
      while (n >= 256) {
        n -= 255;
      }
      return EXP_TABLE[n];
    };
    return _this;
  }();
  function qrPolynomial(num, shift) {
    if (typeof num.length == 'undefined') {
      throw num.length + '/' + shift;
    }
    var _num = function() {
      var offset = 0;
      while (offset < num.length && num[offset] == 0) {
        offset += 1;
      }
      var _num = new Array(num.length - offset + shift);
      for (var i = 0; i < num.length - offset; i += 1) {
        _num[i] = num[i + offset];
      }
      return _num;
    }();
    var _this = {};
    _this.getAt = function(index) {
      return _num[index];
    };
    _this.getLength = function() {
      return _num.length;
    };
    _this.multiply = function(e) {
      var num = new Array(_this.getLength() + e.getLength() - 1);
      for (var i = 0; i < _this.getLength(); i += 1) {
        for (var j = 0; j < e.getLength(); j += 1) {
          num[i + j] ^= QRMath.gexp(QRMath.glog(_this.getAt(i) ) + QRMath.glog(e.getAt(j) ) );
        }
      }
      return qrPolynomial(num, 0);
    };
    _this.mod = function(e) {
      if (_this.getLength() - e.getLength() < 0) {
        return _this;
      }
      var ratio = QRMath.glog(_this.getAt(0) ) - QRMath.glog(e.getAt(0) );
      var num = new Array(_this.getLength() );
      for (var i = 0; i < _this.getLength(); i += 1) {
        num[i] = _this.getAt(i);
      }
      for (var i = 0; i < e.getLength(); i += 1) {
        num[i] ^= QRMath.gexp(QRMath.glog(e.getAt(i) ) + ratio);
      }
      return qrPolynomial(num, 0).mod(e);
    };
    return _this;
  };
  var QRRSBlock = function() {
    var RS_BLOCK_TABLE = [
      [1, 26, 19],
      [1, 26, 16],
      [1, 26, 13],
      [1, 26, 9],
      [1, 44, 34],
      [1, 44, 28],
      [1, 44, 22],
      [1, 44, 16],
      [1, 70, 55],
      [1, 70, 44],
      [2, 35, 17],
      [2, 35, 13],
      [1, 100, 80],
      [2, 50, 32],
      [2, 50, 24],
      [4, 25, 9],
      [1, 134, 108],
      [2, 67, 43],
      [2, 33, 15, 2, 34, 16],
      [2, 33, 11, 2, 34, 12],
      [2, 86, 68],
      [4, 43, 27],
      [4, 43, 19],
      [4, 43, 15],
      [2, 98, 78],
      [4, 49, 31],
      [2, 32, 14, 4, 33, 15],
      [4, 39, 13, 1, 40, 14],
      [2, 121, 97],
      [2, 60, 38, 2, 61, 39],
      [4, 40, 18, 2, 41, 19],
      [4, 40, 14, 2, 41, 15],
      [2, 146, 116],
      [3, 58, 36, 2, 59, 37],
      [4, 36, 16, 4, 37, 17],
      [4, 36, 12, 4, 37, 13],
      [2, 86, 68, 2, 87, 69],
      [4, 69, 43, 1, 70, 44],
      [6, 43, 19, 2, 44, 20],
      [6, 43, 15, 2, 44, 16],
      [4, 101, 81],
      [1, 80, 50, 4, 81, 51],
      [4, 50, 22, 4, 51, 23],
      [3, 36, 12, 8, 37, 13],
      [2, 116, 92, 2, 117, 93],
      [6, 58, 36, 2, 59, 37],
      [4, 46, 20, 6, 47, 21],
      [7, 42, 14, 4, 43, 15],
      [4, 133, 107],
      [8, 59, 37, 1, 60, 38],
      [8, 44, 20, 4, 45, 21],
      [12, 33, 11, 4, 34, 12],
      [3, 145, 115, 1, 146, 116],
      [4, 64, 40, 5, 65, 41],
      [11, 36, 16, 5, 37, 17],
      [11, 36, 12, 5, 37, 13],
      [5, 109, 87, 1, 110, 88],
      [5, 65, 41, 5, 66, 42],
      [5, 54, 24, 7, 55, 25],
      [11, 36, 12, 7, 37, 13],
      [5, 122, 98, 1, 123, 99],
      [7, 73, 45, 3, 74, 46],
      [15, 43, 19, 2, 44, 20],
      [3, 45, 15, 13, 46, 16],
      [1, 135, 107, 5, 136, 108],
      [10, 74, 46, 1, 75, 47],
      [1, 50, 22, 15, 51, 23],
      [2, 42, 14, 17, 43, 15],
      [5, 150, 120, 1, 151, 121],
      [9, 69, 43, 4, 70, 44],
      [17, 50, 22, 1, 51, 23],
      [2, 42, 14, 19, 43, 15],
      [3, 141, 113, 4, 142, 114],
      [3, 70, 44, 11, 71, 45],
      [17, 47, 21, 4, 48, 22],
      [9, 39, 13, 16, 40, 14],
      [3, 135, 107, 5, 136, 108],
      [3, 67, 41, 13, 68, 42],
      [15, 54, 24, 5, 55, 25],
      [15, 43, 15, 10, 44, 16],
      [4, 144, 116, 4, 145, 117],
      [17, 68, 42],
      [17, 50, 22, 6, 51, 23],
      [19, 46, 16, 6, 47, 17],
      [2, 139, 111, 7, 140, 112],
      [17, 74, 46],
      [7, 54, 24, 16, 55, 25],
      [34, 37, 13],
      [4, 151, 121, 5, 152, 122],
      [4, 75, 47, 14, 76, 48],
      [11, 54, 24, 14, 55, 25],
      [16, 45, 15, 14, 46, 16],
      [6, 147, 117, 4, 148, 118],
      [6, 73, 45, 14, 74, 46],
      [11, 54, 24, 16, 55, 25],
      [30, 46, 16, 2, 47, 17],
      [8, 132, 106, 4, 133, 107],
      [8, 75, 47, 13, 76, 48],
      [7, 54, 24, 22, 55, 25],
      [22, 45, 15, 13, 46, 16],
      [10, 142, 114, 2, 143, 115],
      [19, 74, 46, 4, 75, 47],
      [28, 50, 22, 6, 51, 23],
      [33, 46, 16, 4, 47, 17],
      [8, 152, 122, 4, 153, 123],
      [22, 73, 45, 3, 74, 46],
      [8, 53, 23, 26, 54, 24],
      [12, 45, 15, 28, 46, 16],
      [3, 147, 117, 10, 148, 118],
      [3, 73, 45, 23, 74, 46],
      [4, 54, 24, 31, 55, 25],
      [11, 45, 15, 31, 46, 16],
      [7, 146, 116, 7, 147, 117],
      [21, 73, 45, 7, 74, 46],
      [1, 53, 23, 37, 54, 24],
      [19, 45, 15, 26, 46, 16],
      [5, 145, 115, 10, 146, 116],
      [19, 75, 47, 10, 76, 48],
      [15, 54, 24, 25, 55, 25],
      [23, 45, 15, 25, 46, 16],
      [13, 145, 115, 3, 146, 116],
      [2, 74, 46, 29, 75, 47],
      [42, 54, 24, 1, 55, 25],
      [23, 45, 15, 28, 46, 16],
      [17, 145, 115],
      [10, 74, 46, 23, 75, 47],
      [10, 54, 24, 35, 55, 25],
      [19, 45, 15, 35, 46, 16],
      [17, 145, 115, 1, 146, 116],
      [14, 74, 46, 21, 75, 47],
      [29, 54, 24, 19, 55, 25],
      [11, 45, 15, 46, 46, 16],
      [13, 145, 115, 6, 146, 116],
      [14, 74, 46, 23, 75, 47],
      [44, 54, 24, 7, 55, 25],
      [59, 46, 16, 1, 47, 17],
      [12, 151, 121, 7, 152, 122],
      [12, 75, 47, 26, 76, 48],
      [39, 54, 24, 14, 55, 25],
      [22, 45, 15, 41, 46, 16],
      [6, 151, 121, 14, 152, 122],
      [6, 75, 47, 34, 76, 48],
      [46, 54, 24, 10, 55, 25],
      [2, 45, 15, 64, 46, 16],
      [17, 152, 122, 4, 153, 123],
      [29, 74, 46, 14, 75, 47],
      [49, 54, 24, 10, 55, 25],
      [24, 45, 15, 46, 46, 16],
      [4, 152, 122, 18, 153, 123],
      [13, 74, 46, 32, 75, 47],
      [48, 54, 24, 14, 55, 25],
      [42, 45, 15, 32, 46, 16],
      [20, 147, 117, 4, 148, 118],
      [40, 75, 47, 7, 76, 48],
      [43, 54, 24, 22, 55, 25],
      [10, 45, 15, 67, 46, 16],
      [19, 148, 118, 6, 149, 119],
      [18, 75, 47, 31, 76, 48],
      [34, 54, 24, 34, 55, 25],
      [20, 45, 15, 61, 46, 16]
    ];
    var qrRSBlock = function(totalCount, dataCount) {
      var _this = {};
      _this.totalCount = totalCount;
      _this.dataCount = dataCount;
      return _this;
    };
    var _this = {};
    var getRsBlockTable = function(typeNumber, errorCorrectionLevel) {
      switch(errorCorrectionLevel) {
      case QRErrorCorrectionLevel.L :
        return RS_BLOCK_TABLE[(typeNumber - 1) * 4 + 0];
      case QRErrorCorrectionLevel.M :
        return RS_BLOCK_TABLE[(typeNumber - 1) * 4 + 1];
      case QRErrorCorrectionLevel.Q :
        return RS_BLOCK_TABLE[(typeNumber - 1) * 4 + 2];
      case QRErrorCorrectionLevel.H :
        return RS_BLOCK_TABLE[(typeNumber - 1) * 4 + 3];
      default :
        return undefined;
      }
    };
    _this.getRSBlocks = function(typeNumber, errorCorrectionLevel) {
      var rsBlock = getRsBlockTable(typeNumber, errorCorrectionLevel);
      if (typeof rsBlock == 'undefined') {
        throw 'bad rs block @ typeNumber:' + typeNumber +
            '/errorCorrectionLevel:' + errorCorrectionLevel;
      }
      var length = rsBlock.length / 3;
      var list = [];
      for (var i = 0; i < length; i += 1) {
        var count = rsBlock[i * 3 + 0];
        var totalCount = rsBlock[i * 3 + 1];
        var dataCount = rsBlock[i * 3 + 2];
        for (var j = 0; j < count; j += 1) {
          list.push(qrRSBlock(totalCount, dataCount) );
        }
      }
      return list;
    };
    return _this;
  }();
  var qrBitBuffer = function() {
    var _buffer = [];
    var _length = 0;
    var _this = {};
    _this.getBuffer = function() {
      return _buffer;
    };
    _this.getAt = function(index) {
      var bufIndex = Math.floor(index / 8);
      return ( (_buffer[bufIndex] >>> (7 - index % 8) ) & 1) == 1;
    };
    _this.put = function(num, length) {
      for (var i = 0; i < length; i += 1) {
        _this.putBit( ( (num >>> (length - i - 1) ) & 1) == 1);
      }
    };
    _this.getLengthInBits = function() {
      return _length;
    };
    _this.putBit = function(bit) {
      var bufIndex = Math.floor(_length / 8);
      if (_buffer.length <= bufIndex) {
        _buffer.push(0);
      }
      if (bit) {
        _buffer[bufIndex] |= (0x80 >>> (_length % 8) );
      }
      _length += 1;
    };
    return _this;
  };
  var qrNumber = function(data) {
    var _mode = QRMode.MODE_NUMBER;
    var _data = data;
    var _this = {};
    _this.getMode = function() {
      return _mode;
    };
    _this.getLength = function(buffer) {
      return _data.length;
    };
    _this.write = function(buffer) {
      var data = _data;
      var i = 0;
      while (i + 2 < data.length) {
        buffer.put(strToNum(data.substring(i, i + 3) ), 10);
        i += 3;
      }
      if (i < data.length) {
        if (data.length - i == 1) {
          buffer.put(strToNum(data.substring(i, i + 1) ), 4);
        } else if (data.length - i == 2) {
          buffer.put(strToNum(data.substring(i, i + 2) ), 7);
        }
      }
    };
    var strToNum = function(s) {
      var num = 0;
      for (var i = 0; i < s.length; i += 1) {
        num = num * 10 + chatToNum(s.charAt(i) );
      }
      return num;
    };
    var chatToNum = function(c) {
      if ('0' <= c && c <= '9') {
        return c.charCodeAt(0) - '0'.charCodeAt(0);
      }
      throw 'illegal char :' + c;
    };
    return _this;
  };
  var qrAlphaNum = function(data) {
    var _mode = QRMode.MODE_ALPHA_NUM;
    var _data = data;
    var _this = {};
    _this.getMode = function() {
      return _mode;
    };
    _this.getLength = function(buffer) {
      return _data.length;
    };
    _this.write = function(buffer) {
      var s = _data;
      var i = 0;
      while (i + 1 < s.length) {
        buffer.put(
          getCode(s.charAt(i) ) * 45 +
          getCode(s.charAt(i + 1) ), 11);
        i += 2;
      }
      if (i < s.length) {
        buffer.put(getCode(s.charAt(i) ), 6);
      }
    };
    var getCode = function(c) {
      if ('0' <= c && c <= '9') {
        return c.charCodeAt(0) - '0'.charCodeAt(0);
      } else if ('A' <= c && c <= 'Z') {
        return c.charCodeAt(0) - 'A'.charCodeAt(0) + 10;
      } else {
        switch (c) {
        case ' ' : return 36;
        case '$' : return 37;
        case '%' : return 38;
        case '*' : return 39;
        case '+' : return 40;
        case '-' : return 41;
        case '.' : return 42;
        case '/' : return 43;
        case ':' : return 44;
        default :
          throw 'illegal char :' + c;
        }
      }
    };
    return _this;
  };
  var qr8BitByte = function(data) {
    var _mode = QRMode.MODE_8BIT_BYTE;
    var _data = data;
    var _bytes = qrcode.stringToBytes(data);
    var _this = {};
    _this.getMode = function() {
      return _mode;
    };
    _this.getLength = function(buffer) {
      return _bytes.length;
    };
    _this.write = function(buffer) {
      for (var i = 0; i < _bytes.length; i += 1) {
        buffer.put(_bytes[i], 8);
      }
    };
    return _this;
  };
  var qrKanji = function(data) {
    var _mode = QRMode.MODE_KANJI;
    var _data = data;
    var stringToBytes = qrcode.stringToBytesFuncs['SJIS'];
    if (!stringToBytes) {
      throw 'sjis not supported.';
    }
    !function(c, code) {
      var test = stringToBytes(c);
      if (test.length != 2 || ( (test[0] << 8) | test[1]) != code) {
        throw 'sjis not supported.';
      }
    }('\u53cb', 0x9746);
    var _bytes = stringToBytes(data);
    var _this = {};
    _this.getMode = function() {
      return _mode;
    };
    _this.getLength = function(buffer) {
      return ~~(_bytes.length / 2);
    };
    _this.write = function(buffer) {
      var data = _bytes;
      var i = 0;
      while (i + 1 < data.length) {
        var c = ( (0xff & data[i]) << 8) | (0xff & data[i + 1]);
        if (0x8140 <= c && c <= 0x9FFC) {
          c -= 0x8140;
        } else if (0xE040 <= c && c <= 0xEBBF) {
          c -= 0xC140;
        } else {
          throw 'illegal char at ' + (i + 1) + '/' + c;
        }
        c = ( (c >>> 8) & 0xff) * 0xC0 + (c & 0xff);
        buffer.put(c, 13);
        i += 2;
      }
      if (i < data.length) {
        throw 'illegal char at ' + (i + 1);
      }
    };
    return _this;
  };
  var byteArrayOutputStream = function() {
    var _bytes = [];
    var _this = {};
    _this.writeByte = function(b) {
      _bytes.push(b & 0xff);
    };
    _this.writeShort = function(i) {
      _this.writeByte(i);
      _this.writeByte(i >>> 8);
    };
    _this.writeBytes = function(b, off, len) {
      off = off || 0;
      len = len || b.length;
      for (var i = 0; i < len; i += 1) {
        _this.writeByte(b[i + off]);
      }
    };
    _this.writeString = function(s) {
      for (var i = 0; i < s.length; i += 1) {
        _this.writeByte(s.charCodeAt(i) );
      }
    };
    _this.toByteArray = function() {
      return _bytes;
    };
    _this.toString = function() {
      var s = '';
      s += '[';
      for (var i = 0; i < _bytes.length; i += 1) {
        if (i > 0) {
          s += ',';
        }
        s += _bytes[i];
      }
      s += ']';
      return s;
    };
    return _this;
  };
  var base64EncodeOutputStream = function() {
    var _buffer = 0;
    var _buflen = 0;
    var _length = 0;
    var _base64 = '';
    var _this = {};
    var writeEncoded = function(b) {
      _base64 += String.fromCharCode(encode(b & 0x3f) );
    };
    var encode = function(n) {
      if (n < 0) {
      } else if (n < 26) {
        return 0x41 + n;
      } else if (n < 52) {
        return 0x61 + (n - 26);
      } else if (n < 62) {
        return 0x30 + (n - 52);
      } else if (n == 62) {
        return 0x2b;
      } else if (n == 63) {
        return 0x2f;
      }
      throw 'n:' + n;
    };
    _this.writeByte = function(n) {
      _buffer = (_buffer << 8) | (n & 0xff);
      _buflen += 8;
      _length += 1;
      while (_buflen >= 6) {
        writeEncoded(_buffer >>> (_buflen - 6) );
        _buflen -= 6;
      }
    };
    _this.flush = function() {
      if (_buflen > 0) {
        writeEncoded(_buffer << (6 - _buflen) );
        _buffer = 0;
        _buflen = 0;
      }
      if (_length % 3 != 0) {
        var padlen = 3 - _length % 3;
        for (var i = 0; i < padlen; i += 1) {
          _base64 += '=';
        }
      }
    };
    _this.toString = function() {
      return _base64;
    };
    return _this;
  };
  var base64DecodeInputStream = function(str) {
    var _str = str;
    var _pos = 0;
    var _buffer = 0;
    var _buflen = 0;
    var _this = {};
    _this.read = function() {
      while (_buflen < 8) {
        if (_pos >= _str.length) {
          if (_buflen == 0) {
            return -1;
          }
          throw 'unexpected end of file./' + _buflen;
        }
        var c = _str.charAt(_pos);
        _pos += 1;
        if (c == '=') {
          _buflen = 0;
          return -1;
        } else if (c.match(/^\s$/) ) {
          continue;
        }
        _buffer = (_buffer << 6) | decode(c.charCodeAt(0) );
        _buflen += 6;
      }
      var n = (_buffer >>> (_buflen - 8) ) & 0xff;
      _buflen -= 8;
      return n;
    };
    var decode = function(c) {
      if (0x41 <= c && c <= 0x5a) {
        return c - 0x41;
      } else if (0x61 <= c && c <= 0x7a) {
        return c - 0x61 + 26;
      } else if (0x30 <= c && c <= 0x39) {
        return c - 0x30 + 52;
      } else if (c == 0x2b) {
        return 62;
      } else if (c == 0x2f) {
        return 63;
      } else {
        throw 'c:' + c;
      }
    };
    return _this;
  };
  var gifImage = function(width, height) {
    var _width = width;
    var _height = height;
    var _data = new Array(width * height);
    var _this = {};
    _this.setPixel = function(x, y, pixel) {
      _data[y * _width + x] = pixel;
    };
    _this.write = function(out) {
      out.writeString('GIF87a');
      out.writeShort(_width);
      out.writeShort(_height);
      out.writeByte(0x80);
      out.writeByte(0);
      out.writeByte(0);
      out.writeByte(0x00);
      out.writeByte(0x00);
      out.writeByte(0x00);
      out.writeByte(0xff);
      out.writeByte(0xff);
      out.writeByte(0xff);
      out.writeString(',');
      out.writeShort(0);
      out.writeShort(0);
      out.writeShort(_width);
      out.writeShort(_height);
      out.writeByte(0);
      var lzwMinCodeSize = 2;
      var raster = getLZWRaster(lzwMinCodeSize);
      out.writeByte(lzwMinCodeSize);
      var offset = 0;
      while (raster.length - offset > 255) {
        out.writeByte(255);
        out.writeBytes(raster, offset, 255);
        offset += 255;
      }
      out.writeByte(raster.length - offset);
      out.writeBytes(raster, offset, raster.length - offset);
      out.writeByte(0x00);
      out.writeString(';');
    };
    var bitOutputStream = function(out) {
      var _out = out;
      var _bitLength = 0;
      var _bitBuffer = 0;
      var _this = {};
      _this.write = function(data, length) {
        if ( (data >>> length) != 0) {
          throw 'length over';
        }
        while (_bitLength + length >= 8) {
          _out.writeByte(0xff & ( (data << _bitLength) | _bitBuffer) );
          length -= (8 - _bitLength);
          data >>>= (8 - _bitLength);
          _bitBuffer = 0;
          _bitLength = 0;
        }
        _bitBuffer = (data << _bitLength) | _bitBuffer;
        _bitLength = _bitLength + length;
      };
      _this.flush = function() {
        if (_bitLength > 0) {
          _out.writeByte(_bitBuffer);
        }
      };
      return _this;
    };
    var getLZWRaster = function(lzwMinCodeSize) {
      var clearCode = 1 << lzwMinCodeSize;
      var endCode = (1 << lzwMinCodeSize) + 1;
      var bitLength = lzwMinCodeSize + 1;
      var table = lzwTable();
      for (var i = 0; i < clearCode; i += 1) {
        table.add(String.fromCharCode(i) );
      }
      table.add(String.fromCharCode(clearCode) );
      table.add(String.fromCharCode(endCode) );
      var byteOut = byteArrayOutputStream();
      var bitOut = bitOutputStream(byteOut);
      bitOut.write(clearCode, bitLength);
      var dataIndex = 0;
      var s = String.fromCharCode(_data[dataIndex]);
      dataIndex += 1;
      while (dataIndex < _data.length) {
        var c = String.fromCharCode(_data[dataIndex]);
        dataIndex += 1;
        if (table.contains(s + c) ) {
          s = s + c;
        } else {
          bitOut.write(table.indexOf(s), bitLength);
          if (table.size() < 0xfff) {
            if (table.size() == (1 << bitLength) ) {
              bitLength += 1;
            }
            table.add(s + c);
          }
          s = c;
        }
      }
      bitOut.write(table.indexOf(s), bitLength);
      bitOut.write(endCode, bitLength);
      bitOut.flush();
      return byteOut.toByteArray();
    };
    var lzwTable = function() {
      var _map = {};
      var _size = 0;
      var _this = {};
      _this.add = function(key) {
        if (_this.contains(key) ) {
          throw 'dup key:' + key;
        }
        _map[key] = _size;
        _size += 1;
      };
      _this.size = function() {
        return _size;
      };
      _this.indexOf = function(key) {
        return _map[key];
      };
      _this.contains = function(key) {
        return typeof _map[key] != 'undefined';
      };
      return _this;
    };
    return _this;
  };
  var createDataURL = function(width, height, getPixel) {
    var gif = gifImage(width, height);
    for (var y = 0; y < height; y += 1) {
      for (var x = 0; x < width; x += 1) {
        gif.setPixel(x, y, getPixel(x, y) );
      }
    }
    var b = byteArrayOutputStream();
    gif.write(b);
    var base64 = base64EncodeOutputStream();
    var bytes = b.toByteArray();
    for (var i = 0; i < bytes.length; i += 1) {
      base64.writeByte(bytes[i]);
    }
    base64.flush();
    return 'data:image/gif;base64,' + base64;
  };
  return qrcode;
}();
!function() {
  qrcode.stringToBytesFuncs['UTF-8'] = function(s) {
    function toUTF8Array(str) {
      var utf8 = [];
      for (var i=0; i < str.length; i++) {
        var charcode = str.charCodeAt(i);
        if (charcode < 0x80) utf8.push(charcode);
        else if (charcode < 0x800) {
          utf8.push(0xc0 | (charcode >> 6),
              0x80 | (charcode & 0x3f));
        }
        else if (charcode < 0xd800 || charcode >= 0xe000) {
          utf8.push(0xe0 | (charcode >> 12),
              0x80 | ((charcode>>6) & 0x3f),
              0x80 | (charcode & 0x3f));
        }
        else {
          i++;
          charcode = 0x10000 + (((charcode & 0x3ff)<<10)
            | (str.charCodeAt(i) & 0x3ff));
          utf8.push(0xf0 | (charcode >>18),
              0x80 | ((charcode>>12) & 0x3f),
              0x80 | ((charcode>>6) & 0x3f),
              0x80 | (charcode & 0x3f));
        }
      }
      return utf8;
    }
    return toUTF8Array(s);
  };
}();
'''

# ---------------------------------------------------------------- web client (single page, no external resources)
PAGE = r"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="referrer" content="no-referrer">
<meta name="theme-color" content="#0f1115">
<link rel="manifest" href="/manifest.webmanifest">
<link rel="icon" href="/icon.svg" type="image/svg+xml">
<link rel="apple-touch-icon" href="/icon-192.png">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-title" content="Messenger">
<title>Private Messenger</title>
<style>
:root{--bg:#0f1115;--panel:#171a21;--panel2:#1e222b;--line:#2a2f3a;--txt:#e6e8ee;--dim:#8b93a5;--acc:#2dd4bf;--accfg:#04201c;--bad:#f87171;--warn:#fbbf24;--ok:#4ade80;--me:#134e4a;--fs:14px}
:root[data-theme=light]{--bg:#f4f5f8;--panel:#fff;--panel2:#eef0f5;--line:#d9dde6;--txt:#161a22;--dim:#5b6475;--acc:#0d9488;--accfg:#fff;--bad:#dc2626;--warn:#b45309;--ok:#15803d;--me:#c9f2ec}
@media(prefers-color-scheme:light){:root[data-theme=system]{--bg:#f4f5f8;--panel:#fff;--panel2:#eef0f5;--line:#d9dde6;--txt:#161a22;--dim:#5b6475;--acc:#0d9488;--accfg:#fff;--bad:#dc2626;--warn:#b45309;--ok:#15803d;--me:#c9f2ec}}
*{box-sizing:border-box}
html,body{height:100%;margin:0}
body{background:var(--bg);color:var(--txt);font:var(--fs)/1.4 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}
button,input,select,textarea{font:inherit;color:inherit}
button{background:var(--panel2);border:1px solid var(--line);border-radius:8px;padding:7px 12px;cursor:pointer}
button:hover{border-color:var(--dim)}
button.on{background:var(--acc);color:var(--accfg);border-color:var(--acc)}
button.danger{border-color:var(--bad);color:var(--bad)}
button.small{padding:3px 8px;font-size:12px}
button:disabled{opacity:.5;cursor:default}
input[type=text],input[type=password],input[type=number],select{background:var(--panel2);border:1px solid var(--line);border-radius:8px;padding:8px 10px;width:100%}
input:focus-visible,button:focus-visible,select:focus-visible{outline:2px solid var(--acc);outline-offset:1px}
[hidden]{display:none!important}
b{font-weight:600}
.dim{color:var(--dim)}
.w100{width:100%}
.nomb{margin-bottom:0}
.fs12{font-size:12px}
.screen{min-height:100%;display:grid;place-items:center;padding:20px}
.card{background:var(--panel);border:1px solid var(--line);border-radius:14px;padding:24px;max-width:440px;width:100%}
.card h1{margin:0 0 6px;font-size:1.5em}
.card p{color:var(--dim);margin:6px 0 12px}
.card form>*{margin-bottom:10px}
.err{color:var(--bad);min-height:1.3em;margin:4px 0 0}
.pill{font-size:12px;font-weight:400;padding:2px 8px;border-radius:99px;background:var(--panel2);color:var(--dim);white-space:nowrap}
.pill.ok{color:var(--ok)}.pill.bad{color:var(--bad)}.pill.warn{color:var(--warn)}
.dot{width:9px;height:9px;border-radius:50%;background:var(--dim);flex:none}
.dot.on,.dot.connected,.dot.online{background:var(--ok)}.dot.connected{box-shadow:0 0 0 3px rgba(74,222,128,.28)}.dot.connecting{background:var(--warn)}.dot.failed,.dot.closed{background:var(--bad)}
/* messenger layout */
#msgr{height:100%;display:grid;grid-template-columns:290px minmax(0,1fr) 350px}
.col{display:flex;flex-direction:column;min-height:0;min-width:0;border-right:1px solid var(--line);background:var(--panel)}
.col.mid{background:var(--bg)}
.col.right{border-right:0;border-left:1px solid var(--line)}
.sec{padding:10px;border-bottom:1px solid var(--line)}
.sec.grow{flex:1;overflow:auto;border-bottom:0}
.sh{display:flex;align-items:center;gap:8px;margin-bottom:8px}
.sh b{flex:1}
.item{display:flex;align-items:center;gap:8px;padding:7px 8px;border-radius:8px;cursor:pointer}
.item:hover{background:var(--panel2)}
.item.sel{background:var(--panel2);outline:1px solid var(--acc)}
.item .nm{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.item .sub{display:block;font-size:12px;color:var(--dim);overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.badge{background:var(--acc);color:var(--accfg);border-radius:99px;font-size:11px;padding:1px 7px}
.drop{margin-top:8px;border:2px dashed var(--line);border-radius:10px;padding:10px;text-align:center;color:var(--dim);font-size:12px}
.drop.over{border-color:var(--acc);color:var(--acc)}
.foot{display:flex;flex-wrap:wrap;gap:6px;padding:10px;border-top:1px solid var(--line)}
.mhd{display:flex;align-items:center;gap:8px;padding:10px 12px;border-bottom:1px solid var(--line);background:var(--panel)}
.mhd .t{flex:1;min-width:0}
.mhd .t b{display:block;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.mobile{display:none}
#log{flex:1;overflow:auto;padding:12px;display:flex;flex-direction:column;gap:6px}
.msg{background:var(--panel2);border-radius:10px;padding:6px 10px;max-width:78%;overflow-wrap:anywhere;white-space:pre-wrap;align-self:flex-start}
.msg.out{align-self:flex-end;background:var(--me)}
.nbar{display:flex;gap:8px;align-items:center;padding:8px 12px;background:var(--panel2);border-bottom:1px solid var(--line)}.nbar span{flex:1}
.qrbox{display:flex;justify-content:center;padding:8px}.qrbox svg{max-width:100%;height:auto;border-radius:8px}
.nbar.bad{background:#4a1d1d;border-bottom-color:var(--bad)}
.msg .meta{font-size:11px;color:var(--dim);white-space:normal}
.msg.sys{background:none;align-self:center;color:var(--dim);font-size:12px;text-align:center;white-space:normal}
.msg button{margin-top:4px}
#empty{margin:auto;text-align:center;color:var(--dim);max-width:380px;padding:20px}
#xfers,#rxfers{max-height:30%;overflow:auto;padding:0 10px;display:flex;flex-direction:column;gap:6px}
.xfer{background:var(--panel2);border-radius:8px;padding:7px 9px;font-size:12px;margin-bottom:2px}
.xfer .top{display:flex;justify-content:space-between;gap:8px;overflow-wrap:anywhere}
.bar{height:6px;background:var(--bg);border-radius:4px;margin:5px 0;overflow:hidden}
.bar i{display:block;height:100%;width:0;background:var(--acc)}
.xfer .row{display:flex;gap:6px;align-items:center;color:var(--dim)}
.xfer a{color:var(--acc)}
.form{display:flex;gap:6px;padding:10px;border-top:1px solid var(--line);background:var(--panel)}
.form input[type=text]{flex:1}
#info{overflow:auto;padding:10px;display:flex;flex-direction:column;gap:10px}
.icard{background:var(--panel2);border-radius:10px;padding:10px 12px}
.icard h3{margin:0 0 6px;font-size:1em}
.kv{display:grid;grid-template-columns:118px minmax(0,1fr);gap:5px 10px;font-size:12px}
.kv .k{color:var(--dim)}
.kv .v{overflow-wrap:anywhere;font-variant-numeric:tabular-nums}
.kv .v small{display:block;color:var(--dim);font-size:11px;margin-top:1px}
.kv .s{grid-column:1/-1;margin-top:6px;color:var(--acc);font-weight:600}
.acts{display:flex;flex-wrap:wrap;gap:6px;margin-top:8px}
/* dialogs */
.ov{position:fixed;inset:0;background:rgba(0,0,0,.55);display:grid;place-items:center;z-index:50;padding:12px}
.dlg{background:var(--panel);border:1px solid var(--line);border-radius:12px;width:min(520px,100%);max-height:90vh;display:flex;flex-direction:column}
.dhd{display:flex;justify-content:space-between;align-items:center;padding:10px 14px;border-bottom:1px solid var(--line);font-weight:600}
.dbody{padding:14px;overflow:auto}
.dbody label{display:block;margin:10px 0 4px}
.dbody .help{color:var(--dim);font-size:12px;margin:3px 0 0}
.grp{margin:14px 0 4px;color:var(--acc);font-weight:600}
.row2{display:flex;gap:8px;align-items:center}
.row2 input[type=checkbox]{width:auto}
textarea{width:100%;background:var(--panel2);border:1px solid var(--line);border-radius:8px;padding:8px;min-height:90px;font:12px/1.3 ui-monospace,Menlo,monospace}
#toasts{position:fixed;left:50%;bottom:16px;transform:translateX(-50%);display:flex;flex-direction:column;gap:6px;z-index:80;width:min(480px,calc(100vw - 24px))}
.toast{background:var(--panel2);border:1px solid var(--line);border-left:4px solid var(--acc);padding:9px 12px;border-radius:8px}
.toast.error{border-left-color:var(--bad)}.toast.warn{border-left-color:var(--warn)}
#dropveil{position:fixed;inset:0;background:rgba(45,212,191,.16);border:4px dashed var(--acc);display:grid;place-items:center;font-size:22px;z-index:70;pointer-events:none}
/* meeting room */
#rapp{height:100%;display:flex;flex-direction:column}
#rapp header{display:flex;flex-wrap:wrap;gap:10px;align-items:center;padding:10px 14px;border-bottom:1px solid var(--line);background:var(--panel)}
#peerbar{display:flex;gap:6px;flex-wrap:wrap;flex:1;min-width:120px}
.chip{display:inline-flex;gap:6px;align-items:center;font-size:12px;background:var(--panel2);border-radius:99px;padding:2px 9px}
.ctrls{display:flex;gap:6px;flex-wrap:wrap}
#rmain{flex:1;display:flex;min-height:0}
#stage{flex:1;overflow:auto;padding:12px}
#grid{display:grid;gap:10px;grid-template-columns:repeat(auto-fit,minmax(280px,1fr))}
.tile{position:relative;background:#000;border-radius:12px;overflow:hidden;aspect-ratio:16/9;border:1px solid var(--line)}
.tile video{width:100%;height:100%;object-fit:cover;background:#000}
.tile.screen video{object-fit:contain}
.tile.mirror video{transform:scaleX(-1)}
.tile .av{position:absolute;inset:0;display:grid;place-items:center;background:var(--panel2);font-size:44px;color:var(--dim)}
.tile .cap{position:absolute;left:8px;bottom:8px;background:rgba(0,0,0,.6);color:#fff;padding:2px 8px;border-radius:6px;font-size:12px}
.volpop{position:absolute;right:6px;top:36px;z-index:3;width:210px;background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:8px;display:flex;flex-direction:column;gap:8px;font-size:12px}.volpop label{display:flex;flex-direction:column;gap:3px}.volpop input{width:100%}
.tile .tc{position:absolute;right:6px;top:6px;display:flex;gap:4px;opacity:0;transition:opacity .15s}
.tile:hover .tc,.tile:focus-within .tc{opacity:1}
#rside{width:340px;border-left:1px solid var(--line);background:var(--panel);display:flex;flex-direction:column;min-height:0}
#rlog{flex:1;overflow:auto;padding:10px;display:flex;flex-direction:column;gap:6px}
#rdrop{margin:8px;border:2px dashed var(--line);border-radius:10px;padding:10px;text-align:center;color:var(--dim)}
#rdrop label{color:var(--acc);cursor:pointer;text-decoration:underline}
#rinspect{position:fixed;top:56px;right:12px;bottom:12px;width:min(560px,calc(100vw - 24px));background:var(--panel);border:1px solid var(--line);border-radius:12px;z-index:20;display:flex;flex-direction:column;box-shadow:0 10px 40px rgba(0,0,0,.5)}
#rinsbody{overflow:auto;padding:10px;display:flex;flex-direction:column;gap:10px}
@media(max-width:1100px){#msgr{grid-template-columns:260px minmax(0,1fr)}.col.right{display:none}#msgr[data-view=right]{grid-template-columns:1fr}#msgr[data-view=right] .col.left,#msgr[data-view=right] .col.mid{display:none}#msgr[data-view=right] .col.right{display:flex;border-left:0}.mobile{display:inline-block}}
@media(max-width:760px){#msgr,#msgr[data-view]{grid-template-columns:1fr}#msgr .col{display:none;border:0}#msgr[data-view=left] .col.left,#msgr[data-view=mid] .col.mid,#msgr[data-view=right] .col.right{display:flex}#rmain{flex-direction:column}#rside{width:auto;height:46%;border-left:0;border-top:1px solid var(--line)}}
</style></head>
<body>
<div id="lock" class="screen" hidden><div class="card">
  <h1>Private Messenger</h1>
  <p id="lockText"></p>
  <form id="lockForm" autocomplete="off">
    <input id="lockPass" type="password" placeholder="Passphrase" autocomplete="off">
    <input id="lockPass2" type="password" placeholder="Repeat passphrase" autocomplete="off" hidden>
    <label class="row2"><input id="lockRemember" type="checkbox"> Stay unlocked on this device (do not ask again after restarting the browser)</label>
    <button id="lockBtn" class="on w100">Unlock</button>
  </form>
  <p class="err" id="lockErr" role="alert"></p>
  <p class="nomb"><button id="lockDiag" class="small" type="button">Save diagnostics file</button></p>
  <p class="nomb"><button id="lockReset" class="small danger" hidden>Forgot passphrase? Erase all local data</button></p>
</div></div>

<div id="msgr" data-view="left" hidden>
  <section class="col left">
    <div class="sec">
      <div class="sh"><b>Accounts</b><span><button id="btnImport" class="small" title="Choose an account, contact or backup file">Import file...</button> <button id="btnGen" class="small on">Generate</button></span></div>
      <input id="importIn" type="file" accept=".json,application/json,.txt,text/plain" multiple hidden>
      <div id="accts"></div>
      <div id="dropAcct" class="drop" role="button" tabindex="0" title="Click to choose files">Drop an account, contact or backup file here, or click to choose</div>
    </div>
    <div class="sec grow">
      <div class="sh"><b>Contacts</b><span id="net" class="pill">offline</span><span><button id="btnScan" class="small" hidden title="Scan a contact QR code with the camera">Scan</button> <button id="btnAddC" class="small">Add</button></span></div>
      <div id="contacts"></div>
    </div>
    <div class="foot">
      <button id="btnMeet" class="small">New meeting link</button>
      <button id="btnCode" class="small">My contact code</button>
      <button id="btnSet" class="small">Settings</button>
      <button id="btnLock" class="small">Lock</button>
    </div>
  </section>
  <section class="col mid">
    <div class="mhd">
      <button id="btnBack" class="small mobile">Back</button>
      <div class="t"><b id="cname">No chat selected</b><span id="cstat" class="dim"></span></div>
      <button id="btnCall" class="small on" hidden>Meeting</button>
      <button id="btnInfo" class="small mobile" hidden>Info</button>
    </div>
    <div id="staleBar" class="nbar" hidden><span>A newer version of this app is available. Reload to use it (an old page can miss messages from new clients).</span><button id="staleBtn" class="small on">Reload now</button></div>
    <div id="saveBar" class="nbar bad" hidden><span id="saveMsg"></span><button id="saveExport" class="small on">Export everything</button></div>
    <div id="storeBar" class="nbar" hidden><span id="storeMsg"></span><button id="storeFix" class="small on">Keep my data</button><button id="storeBackup" class="small">Back up now</button><button id="storeNo" class="small">Dismiss</button></div>
    <div id="notiBar" class="nbar" hidden><span>Turn on desktop notifications and the ring for incoming meetings.</span><button id="notiOn" class="small on">Enable</button><button id="notiNo" class="small">Not now</button></div>
    <div id="log"><div id="empty">Nothing here yet. Generate an account on the left (or drop an exported one), then add a contact by pasting their contact code.</div></div>
    <div id="xfers"></div>
    <form class="form" id="form" hidden>
      <button type="button" id="btnAttach" title="Send a file">File</button>
      <input id="fileIn" type="file" multiple hidden>
      <input id="msgIn" type="text" maxlength="4000" placeholder="Message" autocomplete="off">
      <button class="on">Send</button>
    </form>
  </section>
  <section class="col right"><div class="mhd"><button id="btnBack2" class="small mobile">Back</button><b>Details and connection</b></div><div id="info"></div></section>
</div>

<div id="room" hidden>
  <div id="rjoin" class="screen"><div class="card">
    <h1>Meeting</h1>
    <p>You were invited to a call. No account needed. Audio, video, chat and files go directly between browsers; the server only helps them connect and relays traffic only if a direct path is impossible.</p>
    <form id="rjoinForm"><input id="rname" type="text" maxlength="24" placeholder="Your name" autocomplete="off"><button class="on w100">Join meeting</button></form>
    <p class="err" id="rnote"></p>
    <p class="dim fs12">Everyone in the meeting can see your IP address and device details (open Inspect to see exactly what).</p>
  </div></div>
  <div id="rapp" hidden>
    <header>
      <b>Meeting</b><span id="rconn" class="pill">connecting</span>
      <div id="peerbar"></div>
      <div class="ctrls">
        <button id="bMic">Mic</button><button id="bCam">Camera</button><button id="bScr">Share screen</button><button id="bAudio">Audio settings</button>
        <button id="bLink">Copy link</button><button id="bIns">Inspect</button><button id="bLeave" class="danger">Leave</button><button id="bEnd" class="danger" hidden>End for all</button>
      </div>
    </header>
    <div id="rmain">
      <section id="stage"><div id="grid"></div></section>
      <aside id="rside">
        <div id="rlog"></div>
        <form class="form" id="rform"><input id="rin" type="text" maxlength="4000" placeholder="Message everyone" autocomplete="off"><button class="on">Send</button></form>
        <div id="rdrop">Drop files anywhere, or <label>browse<input id="rfile" type="file" multiple hidden></label></div>
        <div id="rxfers"></div>
      </aside>
    </div>
    <div id="rinspect" hidden><div class="dhd"><span>Inspect everyone</span><span><button class="small" id="rinsCopy">Copy telemetry</button> <button class="small" id="rinsClose">Close</button></span></div><div id="rinsbody"></div></div>
  </div>
</div>

<div id="modals"></div>
<div id="toasts"></div>
<div id="dropveil" hidden>Drop to send</div>
<script>
'use strict';
/* ====================================================================== utils */
const $ = id => document.getElementById(id);
const te = new TextEncoder(), td = new TextDecoder();
function el(tag, cls, text) {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text != null) e.textContent = text;
  return e;
}
const b64u = {
  enc(u8) {
    let s = '';
    for (let i = 0; i < u8.length; i += 0x8000) s += String.fromCharCode.apply(null, u8.subarray(i, i + 0x8000));
    return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  },
  dec(s) {
    s = String(s).replace(/-/g, '+').replace(/_/g, '/');
    while (s.length % 4) s += '=';
    const b = atob(s), u = new Uint8Array(b.length);
    for (let i = 0; i < b.length; i++) u[i] = b.charCodeAt(i);
    return u;
  }
};
const hex = u8 => Array.from(u8, x => x.toString(16).padStart(2, '0')).join('');
const rnd = n => crypto.getRandomValues(new Uint8Array(n));
const sha256 = async u8 => new Uint8Array(await crypto.subtle.digest('SHA-256', u8));
const sleep = ms => new Promise(r => setTimeout(r, ms));
const fmtBytes = n => {
  if (n < 1024) return n + ' B';
  const u = ['KB', 'MB', 'GB', 'TB'];
  let i = -1;
  do { n /= 1024; i++; } while (n >= 1024 && i < u.length - 1);
  return n.toFixed(n < 10 ? 2 : 1) + ' ' + u[i];
};
const fmtRate = k => k >= 1000 ? (k / 1000).toFixed(2) + ' Mbps' : k.toFixed(0) + ' kbps';
const fmtTime = ts => new Date(ts).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' });
const pad2 = n => String(n).padStart(2, '0');
/* full date and time as DD.MM.YY HH:MM:SS (change here to alter every timestamp in the app) */
const fmtDT = ts => { const d = new Date(ts); return pad2(d.getDate()) + '.' + pad2(d.getMonth() + 1) + '.' + pad2(d.getFullYear() % 100) + ' ' + pad2(d.getHours()) + ':' + pad2(d.getMinutes()) + ':' + pad2(d.getSeconds()); };
/* ---------- diagnostics log ----------
   Follows a message from the moment it is written until it is delivered, on both ends: server connection, presence,
   signalling, ICE/connection states, data channel, hello/identity check, send/flush decisions, acks, server queue and
   relay. It never contains message text, keys or full IDs (IDs are cut to 6 characters). Lines go to the browser
   console (F12) and to a ring buffer: Settings > Diagnostics > Copy log, or type pmLog() in the console. */
const APP_BUILD = '__BUILD__';
const QR = (function () { /*__QR__*/ return qrcode; })();
const Log = {
  buf: [], max: 1500, on: true,
  stamp() { const d = new Date(); return pad2(d.getHours()) + ':' + pad2(d.getMinutes()) + ':' + pad2(d.getSeconds()) + '.' + String(d.getMilliseconds()).padStart(3, '0'); },
  w(level, tag, msg, data) {
    let extra = '';
    if (data !== undefined) { try { extra = ' ' + JSON.stringify(data); } catch (e) { extra = ' ' + String(data); } }
    const line = this.stamp() + ' ' + level.padEnd(5) + ' [' + tag + '] ' + msg + extra;
    this.buf.push(line); if (this.buf.length > this.max) this.buf.splice(0, this.buf.length - this.max);
    if (this.on || level === 'WARN' || level === 'ERROR') (level === 'ERROR' ? console.error : level === 'WARN' ? console.warn : console.log)('[pm]', line);
  },
  d(tag, msg, data) { this.w('DEBUG', tag, msg, data); },
  i(tag, msg, data) { this.w('INFO', tag, msg, data); },
  warn(tag, msg, data) { this.w('WARN', tag, msg, data); },
  err(tag, msg, data) { this.w('ERROR', tag, msg, data); },
  text() { return this.buf.join('\n'); }
};
window.pmLog = () => Log.text();
const sid = id => (typeof id === 'string' && id ? id.slice(0, 6) : '-');
const sigKind = d => (d && d.description ? d.description.type : d && d.candidate ? 'candidate' : d && d.poke ? 'poke' : '?');
const candProto = c => { const m = /^candidate:\S+ \d+ (\w+) /.exec((c && c.candidate) || ''); return m ? m[1].toUpperCase() : '?'; };
const candType = c => { const m = /\btyp (\w+)/.exec((c && c.candidate) || ''); return m ? m[1] : '?'; };
const groups = s => s.replace(/(.{4})/g, '$1 ').trim();
const wsUrl = path => (location.protocol === 'https:' ? 'wss://' : 'ws://') + location.host + path;
function toast(msg, kind) {
  const t = el('div', 'toast' + (kind ? ' ' + kind : ''), msg);
  $('toasts').append(t);
  setTimeout(() => t.remove(), kind === 'error' ? 9000 : 5000);
}
function download(name, text, type) {
  const a = el('a');
  a.href = URL.createObjectURL(new Blob([text], { type: type || 'application/json' }));
  a.download = name;
  document.body.append(a); a.click(); a.remove();
  setTimeout(() => URL.revokeObjectURL(a.href), 10000);
}
async function copyText(text, okMsg) {
  try { await navigator.clipboard.writeText(text); toast(okMsg || 'Copied'); }
  catch (e) { modal('Copy this text', body => { const t = el('textarea'); t.value = text; t.readOnly = true; body.append(t); t.select(); }); }
}

/* ---------- modal dialogs ---------- */
function modal(title, build, onClose) {
  const ov = el('div', 'ov'), box = el('div', 'dlg'), hd = el('div', 'dhd'), body = el('div', 'dbody');
  const x = el('button', 'small', 'Close');
  hd.append(el('span', null, title), x);
  box.append(hd, body); ov.append(box); $('modals').append(ov);
  let closed = false;
  const close = () => { if (closed) return; closed = true; ov.remove(); if (onClose) onClose(); };
  x.onclick = close;
  ov.addEventListener('mousedown', e => { if (e.target === ov) close(); });
  build(body, close);
  return close;
}
/* fields: [{key,label,type,value,help,ph,check}] -> Promise<{key:value}|null> */
function ask(title, fields, okText, intro) {
  return new Promise(resolve => {
    let result = null;
    modal(title, (body, close) => {
      if (intro) body.append(el('p', 'dim', intro));
      const form = el('form'), inputs = {};
      for (const f of fields) {
        const wrap = el('div');
        if (f.type === 'checkbox') {
          const row = el('label', 'row2'), c = el('input'); c.type = 'checkbox'; c.checked = !!f.value;
          row.append(c, document.createTextNode(f.label)); wrap.append(row); inputs[f.key] = c;
        } else {
          wrap.append(el('label', null, f.label));
          const i = f.type === 'textarea' ? el('textarea') : el('input');
          if (f.type !== 'textarea') i.type = f.type || 'text';
          i.value = f.value || ''; i.autocomplete = 'off';
          if (f.ph) i.placeholder = f.ph;
          wrap.append(i); inputs[f.key] = i;
        }
        if (f.help) wrap.append(el('p', 'help', f.help));
        form.append(wrap);
      }
      const err = el('p', 'err'), ok = el('button', 'on', okText || 'OK');
      ok.style.marginTop = '12px';
      form.append(err, ok); body.append(form);
      form.onsubmit = e => {
        e.preventDefault();
        const out = {};
        for (const f of fields) out[f.key] = f.type === 'checkbox' ? inputs[f.key].checked : inputs[f.key].value;
        for (const f of fields) {
          const msg = f.check ? f.check(out[f.key], out) : '';
          if (msg) { err.textContent = msg; return; }
        }
        result = out; close();
      };
      const first = form.querySelector('input,textarea'); if (first) setTimeout(() => first.focus(), 30);
    }, () => resolve(result));
  });
}
const confirmBox = (title, text, okText) => ask(title, [], okText || 'Confirm', text).then(r => !!r);

/* ---------- device information (what other parties can learn about this browser) ---------- */
function deviceInfo() {
  const ua = navigator.userAgent, m = re => { const r = ua.match(re); return r ? r[1] : ''; };
  let browser = 'Unknown';
  if (/Edg\//.test(ua)) browser = 'Edge ' + m(/Edg\/([\d.]+)/);
  else if (/OPR\//.test(ua)) browser = 'Opera ' + m(/OPR\/([\d.]+)/);
  else if (/Firefox\/|FxiOS\//.test(ua)) browser = 'Firefox ' + m(/(?:Firefox|FxiOS)\/([\d.]+)/);
  else if (/Chrome\/|CriOS\//.test(ua)) browser = 'Chrome ' + m(/(?:Chrome|CriOS)\/([\d.]+)/);
  else if (/Safari\//.test(ua)) browser = 'Safari ' + m(/Version\/([\d.]+)/);
  let os = 'Unknown';
  if (/Windows NT/.test(ua)) os = 'Windows ' + (m(/Windows NT ([\d.]+)/) === '10.0' ? '10/11' : m(/Windows NT ([\d.]+)/));
  else if (/Android/.test(ua)) os = 'Android ' + m(/Android ([\d.]+)/);
  else if (/iPhone|iPad|iPod/.test(ua)) os = 'iOS ' + m(/OS ([\d_]+)/).replace(/_/g, '.');
  else if (/Mac OS X/.test(ua)) os = 'macOS ' + m(/Mac OS X ([\d_]+)/).replace(/_/g, '.');
  else if (/CrOS/.test(ua)) os = 'ChromeOS';
  else if (/Linux/.test(ua)) os = 'Linux';
  const c = navigator.connection || {};
  return {
    browser: browser.trim(), os: os.trim(),
    screen: screen.width + 'x' + screen.height + ' @' + (window.devicePixelRatio || 1) + 'x',
    window: innerWidth + 'x' + innerHeight,
    lang: navigator.language || '?',
    tz: (Intl.DateTimeFormat().resolvedOptions().timeZone) || '?',
    cpu: String(navigator.hardwareConcurrency || '?') + ' cores' + (navigator.deviceMemory ? ', ~' + navigator.deviceMemory + ' GB RAM' : ''),
    net: (c.effectiveType || '?') + (c.downlink ? ', ' + c.downlink + ' Mbps' : '')
  };
}
const DEVICE_KEYS = ['browser', 'os', 'screen', 'window', 'lang', 'tz', 'cpu', 'net'];
function cleanDevice(d) {
  const o = {};
  for (const k of DEVICE_KEYS) o[k] = d && typeof d[k] === 'string' ? d[k].slice(0, 80) : '?';
  return o;
}
const DEVICE_HELP = {
  browser: 'Browser name and version. Websites and peers can always read this.',
  os: 'Operating system, taken from the browser identification string.',
  screen: 'Physical screen size and pixel density.',
  window: 'Size of the browser window right now.',
  lang: 'Preferred browser language.',
  tz: 'Your time zone, which hints at where you are.',
  cpu: 'Processor threads and (approximate) memory reported by the browser.',
  net: 'Connection quality class reported by the browser (not available in every browser).'
};

/* ====================================================================== encrypted local vault
   Everything the user owns is stored in IndexedDB as AES-GCM ciphertext. Keys are derived from a passphrase
   (PBKDF2-SHA256) into NON-extractable CryptoKeys that live only in this tab's memory. Record names are
   keyed hashes, so even the structure (who your contacts are) is not visible in storage. */
const Vault = {
  db: null, aes: null, mac: null, dirty: new Map(), chain: Promise.resolve(),
  open() {
    return new Promise((res, rej) => {
      const r = indexedDB.open('pm-vault', 1);
      r.onupgradeneeded = () => { r.result.createObjectStore('meta'); r.result.createObjectStore('data'); };
      r.onsuccess = () => { this.db = r.result; res(); };
      r.onerror = () => rej(r.error);
    });
  },
  _store(name, mode) { return (mode === 'readwrite' ? this.db.transaction(name, mode, { durability: 'strict' }) : this.db.transaction(name, mode)).objectStore(name); },
  /* resolves only when the whole transaction has COMMITTED, not merely when the request succeeded; otherwise
     "saved" can be reported (and the tab closed) while the data is still in flight and is then lost */
  _req(r) {
    return new Promise((res, rej) => {
      const tx = r.transaction; let v;
      r.onsuccess = () => { v = r.result; };
      r.onerror = () => rej(r.error);
      tx.oncomplete = () => res(v);
      tx.onabort = () => rej(tx.error || new Error('transaction aborted'));
    });
  },
  getMeta(k) { return this._req(this._store('meta', 'readonly').get(k)); },
  putMeta(k, v) { return this._req(this._store('meta', 'readwrite').put(v, k)); },
  async derive(pass, salt, iter) {
    const base = await crypto.subtle.importKey('raw', te.encode(pass), 'PBKDF2', false, ['deriveBits']);
    const bits = new Uint8Array(await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt, iterations: iter }, base, 512));
    this.aes = await crypto.subtle.importKey('raw', bits.slice(0, 32), 'AES-GCM', false, ['encrypt', 'decrypt']);
    this.mac = await crypto.subtle.importKey('raw', bits.slice(32), { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']);
    bits.fill(0);
  },
  async seal(aad, obj) {
    const iv = rnd(12);
    const ct = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv, additionalData: te.encode(aad) }, this.aes, te.encode(JSON.stringify(obj))));
    return { iv, ct };
  },
  async unseal(aad, rec) {
    const pt = await crypto.subtle.decrypt({ name: 'AES-GCM', iv: rec.iv, additionalData: te.encode(aad) }, this.aes, rec.ct);
    return JSON.parse(td.decode(pt));
  },
  async isSetUp() { return !!(await this.getMeta('kdf')); },
  /* "Stay unlocked on this device": the passphrase is NEVER stored. The two derived keys (non-extractable CryptoKey
     objects, so their bytes cannot be read, only used by this page) are kept in IndexedDB. Anyone who can run this
     page in this browser profile can open the vault; that is the trade-off the user opts into. */
  async remember(on) {
    if (on && this.aes && this.mac) await this._req(this._store('meta', 'readwrite').put({ aes: this.aes, mac: this.mac }, 'remember'));
    else await this._req(this._store('meta', 'readwrite').delete('remember'));
  },
  async isRemembered() { return !!(await this.getMeta('remember')); },
  async tryRemembered() {
    try {
      const r = await this.getMeta('remember'), k = await this.getMeta('kdf');
      if (!r || !r.aes || !r.mac || !k) return false;
      this.aes = r.aes; this.mac = r.mac;
      if ((await this.unseal('check', k.check)) === 'ok') return true;
    } catch (e) { /* stale or unusable: fall back to the passphrase */ }
    this.aes = this.mac = null;
    try { await this.remember(false); } catch (e) { /* ignore */ }
    return false;
  },
  async setup(pass) {
    const salt = rnd(16), iter = 600000;
    await this.derive(pass, salt, iter);
    await this.putMeta('kdf', { salt, iter, check: await this.seal('check', 'ok') });
  },
  async unlock(pass) {
    const k = await this.getMeta('kdf');
    await this.derive(pass, k.salt, k.iter);
    try { if ((await this.unseal('check', k.check)) === 'ok') return true; } catch (e) { /* wrong passphrase */ }
    this.aes = this.mac = null;
    return false;
  },
  async rid(name) { return hex(new Uint8Array(await crypto.subtle.sign('HMAC', this.mac, te.encode(name)))); },
  /* Do ALL the slow work (HMAC, encryption) first and only then open the transaction and write in the same breath.
     A transaction opened before an `await` can be closed by the browser while we wait (TransactionInactiveError); whether
     it survives depends on browser build, OS and load. That bug lost every encrypted record on some Chrome installs while
     the small unencrypted records still saved fine. */
  async save(name, obj) {
    const id = await this.rid(name), rec = await this.seal(id, obj);
    await this._req(this._store('data', 'readwrite').put(rec, id));
  },
  async load(name) {
    const id = await this.rid(name);
    const rec = await this._req(this._store('data', 'readonly').get(id));
    return rec ? this.unseal(id, rec) : null;
  },
  async remove(name) { const id = await this.rid(name); await this._req(this._store('data', 'readwrite').delete(id)); },
  /* debounced, serialized writes so a slow older save can never overwrite a newer one */
  touch(name, getter) {
    const d = this.dirty.get(name);
    if (d) { d.getter = getter; return; }
    this.dirty.set(name, { getter, t: setTimeout(() => this.flushOne(name), 300) });
  },
  flushOne(name) {
    const d = this.dirty.get(name);
    if (!d) return this.chain;
    clearTimeout(d.t); this.dirty.delete(name);
    const tries = d.tries || 0;
    this.chain = this.chain.then(() => this.save(name, d.getter())).then(() => {
      if (this.failing) { this.failing = false; Log.i('vault', 'saving works again'); $('saveBar').hidden = true; }
    }).catch(e => this.saveFailed(name, d, tries, e));
    return this.chain;
  },
  errors: [], failing: false,
  saveFailed(name, d, tries, e) {
    const msg = ((e && e.name) || 'Error') + ': ' + ((e && e.message) || e);
    this.errors.push(new Date().toISOString() + ' ' + name.split(':')[0] + ' try ' + (tries + 1) + ' ' + msg); if (this.errors.length > 20) this.errors.shift();
    Log.err('vault', 'SAVE FAILED: ' + name.split(':')[0] + ' (try ' + (tries + 1) + ')', { err: msg });
    this.failing = true;
    $('saveMsg').textContent = 'Saving to this browser failed (' + msg + '). Your data may NOT survive a restart. Export a backup now.';
    $('saveBar').hidden = false;
    if (tries < 4) setTimeout(() => { if (!this.dirty.has(name)) { this.dirty.set(name, { getter: d.getter, t: null, tries: tries + 1 }); this.flushOne(name); } }, 1000 * Math.pow(3, tries));
  },
  /* Write, read back and delete a probe record through the very same code path the app uses for accounts. */
  async selfTest() {
    try {
      const probe = { n: hex(rnd(8)) };
      await this.save('selftest', probe);
      const back = await this.load('selftest');
      await this.remove('selftest');
      if (!back || back.n !== probe.n) throw new Error('read back a different value');
      Log.i('vault', 'storage self-test passed (encrypted write + read-back)');
      return null;
    } catch (e) {
      const msg = ((e && e.name) || 'Error') + ': ' + ((e && e.message) || e);
      Log.err('vault', 'STORAGE SELF-TEST FAILED: encrypted data cannot be saved in this browser', { err: msg });
      this.errors.push(new Date().toISOString() + ' selftest ' + msg);
      return msg;
    }
  },
  async flushAll() { for (const n of Array.from(this.dirty.keys())) this.flushOne(n); await this.chain; },
  async wipe() {
    if (this.db) this.db.close();
    await new Promise(res => { const r = indexedDB.deleteDatabase('pm-vault'); r.onsuccess = r.onerror = r.onblocked = () => res(); });
  },
  async clearData() {
    await new Promise((res, rej) => { const r = this._store('data', 'readwrite').clear(); r.onsuccess = () => res(); r.onerror = () => rej(r.error); });
  }
};

/* ---------- decrypted working copy (RAM only) ---------- */
const DEFAULTS = { theme: 'dark', font: 14, autoLock: 15, notify: true, preview: false, relayOnly: false, queue: true, ring: true, ringVol: 90, sound: true, push: true, log: true, requests: true, blocked: [], repeat: true, repeatSec: 120, last: '' };
const D = { accounts: [], settings: { ...DEFAULTS }, contacts: new Map(), convs: new Map() };
/* accounts and contacts hold keys: write them straight away (never wait out the debounce), so closing the
   browser right after creating or changing one cannot lose it. Chat history is debounced (see Vault.touch). */
const saveAccounts = () => { Vault.touch('accounts', () => D.accounts); return Vault.flushOne('accounts'); };
const saveSettings = () => { Vault.touch('settings', () => D.settings); return Vault.flushOne('settings'); };
const saveContacts = aid => { Vault.touch('contacts:' + aid, () => D.contacts.get(aid) || []); return Vault.flushOne('contacts:' + aid); };
const saveConv = key => Vault.touch('conv:' + key, () => D.convs.get(key));
const convKey = (aid, cid) => aid + ':' + cid;
function getConv(aid, cid) {
  const k = convKey(aid, cid);
  if (!D.convs.has(k)) D.convs.set(k, { msgs: [] });
  return D.convs.get(k);
}
async function loadAll() {
  D.accounts = (await Vault.load('accounts')) || [];
  D.settings = { ...DEFAULTS, ...((await Vault.load('settings')) || {}) };
  for (const a of D.accounts) {
    const cs = (await Vault.load('contacts:' + a.id)) || [];
    D.contacts.set(a.id, cs);
    for (const c of cs) {
      const conv = await Vault.load('conv:' + convKey(a.id, c.id));
      if (conv) D.convs.set(convKey(a.id, c.id), conv);
    }
  }
}
/* changing the passphrase re-encrypts every record under fresh keys and a fresh salt. New records are written
   first, the key header is switched last and old records are deleted after, so a crash never loses data. */
async function rekey(newPass) {
  await Vault.flushAll();
  const old = await Vault._req(Vault._store('data', 'readonly').getAllKeys());
  const salt = rnd(16), iter = 600000;
  await Vault.derive(newPass, salt, iter);
  await Vault.save('accounts', D.accounts);
  await Vault.save('settings', D.settings);
  for (const a of D.accounts) {
    await Vault.save('contacts:' + a.id, D.contacts.get(a.id) || []);
    for (const c of D.contacts.get(a.id) || []) await Vault.save('conv:' + convKey(a.id, c.id), getConv(a.id, c.id));
  }
  await Vault.putMeta('kdf', { salt, iter, check: await Vault.seal('check', 'ok') });
  if (await Vault.isRemembered()) await Vault.remember(true);  // keep the remembered keys in step with the new passphrase
  for (const k of old) await Vault._req(Vault._store('data', 'readwrite').delete(k));
}

/* ====================================================================== identity (key-based, no server accounts)
   An account is an ECDSA P-256 key pair created in this browser. Its ID is the first 128 bits of SHA-256(public key). */
const ECP = { name: 'ECDSA', namedCurve: 'P-256' }, ECS = { name: 'ECDSA', hash: 'SHA-256' };
const idOf = async raw => hex((await sha256(raw)).slice(0, 16));
function rawFromJwk(j) { const r = new Uint8Array(65); r[0] = 4; r.set(b64u.dec(j.x), 1); r.set(b64u.dec(j.y), 33); return r; }
async function genAccount(name) {
  const kp = await crypto.subtle.generateKey(ECP, true, ['sign', 'verify']);
  const priv = await crypto.subtle.exportKey('jwk', kp.privateKey);
  const raw = new Uint8Array(await crypto.subtle.exportKey('raw', kp.publicKey));
  return { id: await idOf(raw), name, created: Date.now(), priv: { kty: priv.kty, crv: priv.crv, x: priv.x, y: priv.y, d: priv.d }, pub: b64u.enc(raw) };
}
async function checkAccount(a) {  // validates an account object coming from a file
  if (!a || typeof a.name !== 'string' || !a.priv || typeof a.priv.d !== 'string') throw new Error('Not a valid account');
  const raw = rawFromJwk(a.priv);
  const key = await crypto.subtle.importKey('jwk', { ...a.priv, ext: true }, ECP, false, ['sign']);
  const probe = rnd(8), sig = await crypto.subtle.sign(ECS, key, probe);
  const pk = await crypto.subtle.importKey('raw', raw, ECP, false, ['verify']);
  if (!(await crypto.subtle.verify(ECS, pk, sig, probe))) throw new Error('Key pair does not match');
  return { id: await idOf(raw), name: a.name.slice(0, 40) || 'account', created: a.created || Date.now(), priv: { kty: 'EC', crv: 'P-256', x: a.priv.x, y: a.priv.y, d: a.priv.d }, pub: b64u.enc(raw) };
}
async function verifySig(pubRaw, sig, data) {
  const k = await crypto.subtle.importKey('raw', pubRaw, ECP, false, ['verify']);
  return crypto.subtle.verify(ECS, k, sig, data);
}
async function checkPub(pubB64) {  // -> {id, raw}
  const raw = b64u.dec(pubB64);
  if (raw.length !== 65 || raw[0] !== 4) throw new Error('Not a valid public key');
  await crypto.subtle.importKey('raw', raw, ECP, false, ['verify']);  // throws if the point is not on the curve
  return { id: await idOf(raw), raw };
}
/* contact code: a short text that carries a name and a public key; swap it over any trusted channel */
const makeCode = a => 'pm1.' + b64u.enc(te.encode(JSON.stringify({ n: a.name, k: a.pub })));
function parseCode(s) {
  s = String(s).trim();
  if (s.startsWith('pm1.')) { const o = JSON.parse(td.decode(b64u.dec(s.slice(4)))); return { name: String(o.n || '').slice(0, 40), pub: o.k }; }
  const o = JSON.parse(s);
  if (o && o.kind === 'pm-contact') return { name: String(o.name || '').slice(0, 40), pub: o.pub };
  throw new Error('Unrecognised contact code');
}

/* ---------- passphrase-protected files (backups and account exports) ---------- */
async function encryptFile(obj, pass) {
  const salt = rnd(16), iv = rnd(12), iter = 600000;
  const base = await crypto.subtle.importKey('raw', te.encode(pass), 'PBKDF2', false, ['deriveKey']);
  const key = await crypto.subtle.deriveKey({ name: 'PBKDF2', hash: 'SHA-256', salt, iterations: iter }, base, { name: 'AES-GCM', length: 256 }, false, ['encrypt']);
  const ct = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, key, te.encode(JSON.stringify(obj))));
  return { salt: b64u.enc(salt), iter, iv: b64u.enc(iv), ct: b64u.enc(ct) };
}
async function decryptFile(env, pass) {
  const base = await crypto.subtle.importKey('raw', te.encode(pass), 'PBKDF2', false, ['deriveKey']);
  const key = await crypto.subtle.deriveKey({ name: 'PBKDF2', hash: 'SHA-256', salt: b64u.dec(env.salt), iterations: env.iter }, base, { name: 'AES-GCM', length: 256 }, false, ['decrypt']);
  return JSON.parse(td.decode(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: b64u.dec(env.iv) }, key, b64u.dec(env.ct))));
}

/* ====================================================================== ICE configuration */
const ICE = { servers: [], maxPeers: 6, relay: false, queue: 0, vapid: '' };
async function loadIce() {
  try {
    const r = await fetch('/api/config', { cache: 'no-store' });
    if (!r.ok) return;
    const c = await r.json();
    ICE.servers = Array.isArray(c.iceServers) ? c.iceServers : [];
    ICE.maxPeers = c.maxPeers || 6;
    ICE.queue = +c.queue || 0;
    if (c.build && c.build !== APP_BUILD) { Log.warn('app', 'this page is build ' + APP_BUILD + ' but the server runs ' + c.build + ': reload to update'); $('staleBar').hidden = false; }
    ICE.vapid = typeof c.vapid === 'string' ? c.vapid : '';
    ICE.relay = ICE.servers.some(s => [].concat(s.urls).some(u => /^turns?:/.test(u)));
  } catch (e) { /* offline: keep what we have */ }
}
const fpOf = sdp => { const m = /a=fingerprint:\S+ ([0-9A-Fa-f:]+)/.exec(sdp || ''); return m ? m[1].toUpperCase() : ''; };

/* ====================================================================== Link: one WebRTC connection to one peer
   Data channels: 'ctl' (JSON control/chat) and 'file' (chunked files). Media tracks are optional (meeting rooms).
   For contact links, each side signs the two DTLS certificate fingerprints with its account key, so the rendezvous
   server cannot sit in the middle unnoticed. */
class Link {
  constructor(id, o) {
    this.id = id; this.o = o; this.polite = !!o.polite; this.initiator = !!o.initiator;
    this.making = false; this.ignore = false; this.settingAnswer = false; this.hasRemote = false;
    this.senders = new Map(); this.streams = new Map();
    this.state = 'connecting'; this.restarts = 0; this.timer = null; this.closed = false;
    this.authed = !o.auth; this.name = o.name || ''; this.device = null;
    this.prev = new Map(); this.q = Promise.resolve();
    this.tag = (o.auth ? 'link:' : 'room:') + sid(id); this.t0 = Date.now();
    const pc = this.pc = new RTCPeerConnection({ iceServers: ICE.servers, iceTransportPolicy: o.relayOnly ? 'relay' : 'all' });
    this.ctl = pc.createDataChannel('ctl', { negotiated: true, id: 0 });
    this.file = pc.createDataChannel('file', { negotiated: true, id: 1 });
    this.file.binaryType = 'arraybuffer';
    Log.i(this.tag, 'created', { initiator: !!o.initiator, polite: !!o.polite, relayOnly: !!o.relayOnly, iceServers: ICE.servers.length, turn: ICE.relay });
    this.ctl.onopen = () => { Log.i(this.tag, 'control channel OPEN', { afterMs: Date.now() - this.t0 }); this.sendHello(); };
    this.ctl.onclose = () => Log.warn(this.tag, 'control channel CLOSED');
    this.ctl.onerror = e => Log.warn(this.tag, 'control channel error', { err: (e && e.error && e.error.message) || 'unknown' });
    this.file.onopen = () => Log.d(this.tag, 'file channel open');
    this.ctl.onmessage = e => { this.q = this.q.then(() => this.onCtl(e.data)).catch(() => {}); };
    pc.onicecandidate = e => { if (e.candidate) { const ct = candType(e.candidate); this.cands[ct] = (this.cands[ct] || 0) + 1; Log.d(this.tag, 'local candidate', { type: ct, proto: candProto(e.candidate) }); o.signal({ candidate: e.candidate }); } else this.gatherDone(); };
    this.cands = {};
    pc.onicecandidateerror = e => Log.warn(this.tag, 'ICE candidate error (STUN/TURN unreachable?)', { code: e.errorCode, text: e.errorText, url: e.url });
    pc.onicegatheringstatechange = () => Log.d(this.tag, 'ICE gathering ' + pc.iceGatheringState);
    pc.onsignalingstatechange = () => Log.d(this.tag, 'signaling state ' + pc.signalingState);
    pc.onnegotiationneeded = () => this.negotiate();
    pc.ontrack = e => { if (o.ontrack) o.ontrack(e, this); };
    pc.onconnectionstatechange = pc.oniceconnectionstatechange = () => this.stateChanged();
  }
  async negotiate() {
    if (!this.initiator && !this.hasRemote) return;
    try {
      this.making = true;
      await this.pc.setLocalDescription();
      Log.i(this.tag, 'sending ' + this.pc.localDescription.type);
      this.o.signal({ description: this.pc.localDescription });
    } catch (e) { /* closed or superseded */ } finally { this.making = false; }
  }
  async onSignal(d) {
    const pc = this.pc;
    try {
      if (d.description) {
        const desc = d.description;
        const ready = !this.making && (pc.signalingState === 'stable' || this.settingAnswer);
        this.ignore = !this.polite && desc.type === 'offer' && !ready;
        Log.i(this.tag, 'received ' + desc.type, { signalingState: pc.signalingState, making: this.making, ignored: this.ignore });
        if (this.ignore) { Log.warn(this.tag, 'offer collision: ignoring their offer (we are impolite)'); return; }
        this.settingAnswer = desc.type === 'answer';
        await pc.setRemoteDescription(desc);
        this.settingAnswer = false; this.hasRemote = true;
        if (desc.type === 'offer') { await pc.setLocalDescription(); Log.i(this.tag, 'sending answer'); this.o.signal({ description: pc.localDescription }); }
      } else if (d.candidate) {
        Log.d(this.tag, 'remote candidate', { type: candType(d.candidate), proto: candProto(d.candidate) });
        try { await pc.addIceCandidate(d.candidate); } catch (e) { if (!this.ignore) throw e; }
      }
    } catch (e) { Log.err(this.tag, 'signalling error', { err: String(e && e.message || e) }); }
  }
  stateChanged() {
    if (this.closed) return;
    const pc = this.pc, cs = pc.connectionState || pc.iceConnectionState;
    const map = { new: 'connecting', checking: 'connecting', connecting: 'connecting', connected: 'connected', completed: 'connected', disconnected: 'disconnected', failed: 'failed', closed: 'closed' };
    const was = this.state;
    this.state = map[cs] || 'connecting';
    Log.i(this.tag, 'connection ' + was + ' -> ' + this.state, { pc: pc.connectionState, ice: pc.iceConnectionState, afterMs: Date.now() - this.t0 });
    if (this.state === 'connected' && was !== 'connected') this.logPair();
    clearTimeout(this.timer);
    if (this.state === 'connected') this.restarts = 0;
    else if (this.state === 'disconnected') this.timer = setTimeout(() => { if (this.state === 'disconnected') this.retry(); }, 4000);
    else if (this.state === 'failed') this.retry();
    if (this.o.onstate) this.o.onstate(this);
  }
  gatherDone() {
    const n = Object.values(this.cands).reduce((a, b) => a + b, 0);
    if (!n && this.o.onNoPath) this.o.onNoPath();
    if (!n) Log.err(this.tag, 'gathering finished with NO local candidates: this browser/network offers no usable path (UDP blocked, VPN, or a strict WebRTC privacy setting)');
    else if (!this.cands.srflx && !this.cands.relay) Log.warn(this.tag, 'gathering finished: only local-network candidates, no public (STUN) address: peers outside this network cannot reach us directly', this.cands);
    else Log.i(this.tag, 'gathering finished', this.cands);
  }
  async logPair() {  // which network path was chosen (types only, no addresses)
    try {
      const rep = await this.pc.getStats(); let pair = null;
      rep.forEach(r => { if (r.type === 'transport' && r.selectedCandidatePairId) pair = rep.get(r.selectedCandidatePairId); });
      if (!pair) rep.forEach(r => { if (r.type === 'candidate-pair' && (r.selected || (r.nominated && r.state === 'succeeded'))) pair = r; });
      if (!pair) return;
      const l = rep.get(pair.localCandidateId), r = rep.get(pair.remoteCandidateId);
      Log.i(this.tag, 'selected network path', { local: l && l.candidateType, remote: r && r.candidateType, proto: l && l.protocol, rttMs: pair.currentRoundTripTime != null ? Math.round(pair.currentRoundTripTime * 1000) : null });
    } catch (e) { /* closed */ }
  }
  retry() {
    Log.warn(this.tag, 'connection ' + this.state + ': ICE restart ' + (this.restarts + 1) + '/3');
    if (this.restarts >= 3) { Log.err(this.tag, 'GIVING UP on the direct connection'); if (this.o.ongiveup) this.o.ongiveup(this); return; }
    this.restarts++;
    try { this.pc.restartIce(); } catch (e) { /* closed */ }
  }
  sendCtl(obj) {
    if (this.ctl.readyState !== 'open') return false;
    this.ctl.send(JSON.stringify(obj));
    return true;
  }
  authText() {
    const l = this.pc.currentLocalDescription, r = this.pc.currentRemoteDescription;
    return 'pm-link-v1|' + [fpOf(l && l.sdp), fpOf(r && r.sdp)].sort().join('|');
  }
  async sendHello() {
    const msg = { t: 'hello', name: this.o.myName(), device: deviceInfo(), extra: this.o.extra ? this.o.extra() : null, build: APP_BUILD };
    const a = this.o.auth;
    if (a) {
      msg.pub = b64u.enc(a.pubRaw);
      msg.sig = b64u.enc(new Uint8Array(await crypto.subtle.sign(ECS, a.key, te.encode(this.authText()))));
    }
    const sent = this.sendCtl(msg);
    Log.i(this.tag, 'hello sent', { ok: sent, signed: !!a });
    this.helloSent = true;
    if (this.authed && this.peerHello && this.o.onhello) this.o.onhello(this, this.peerHello);  // the peer's hello came first: now it is safe to flush
  }
  async onCtl(raw) {
    let m;
    try { m = JSON.parse(raw); } catch (e) { return; }
    if (!m || typeof m !== 'object') return;
    if (m.t === 'hello') {
      if (this.o.auth) {
        let ok = false;
        try {
          // known contact: must be the saved key. Stranger (they added us, we did not add them): the key must hash to the ID we were contacted from.
          const keyOk = this.o.auth.peerPub ? m.pub === this.o.auth.peerPub : (typeof m.pub === 'string' && (await idOf(b64u.dec(m.pub))) === this.id);
          ok = keyOk && await verifySig(b64u.dec(m.pub), b64u.dec(m.sig), te.encode(this.authText()));
        } catch (e) { ok = false; }
        if (!ok) { Log.err(this.tag, 'identity check FAILED (peer key differs from the saved contact, or signature mismatch)'); if (this.o.onAuthFail) this.o.onAuthFail(this); return; }
        if (!this.o.auth.peerPub) {  // a stranger who proved their identity: keep them only as a pending "message request"
          const adopted = this.o.onStranger ? await this.o.onStranger(this, m) : null;
          if (!adopted) { Log.warn(this.tag, 'stranger refused (requests off, blocked, or too many pending)'); if (this.o.onReject) this.o.onReject(this); return; }
          this.o.auth.peerPub = m.pub;
        }
      }
      this.name = String(m.name || this.name).slice(0, 40) || this.name;
      this.device = cleanDevice(m.device);
      this.authed = true; this.peerHello = m;
      this.peerBuild = typeof m.build === 'string' ? m.build.slice(0, 24) : '';
      Log.i(this.tag, 'hello received, peer authenticated', { afterMs: Date.now() - this.t0, peerBuild: this.peerBuild || 'OLD (none)' });
      if (this.peerBuild !== APP_BUILD) Log.warn(this.tag, 'peer runs a different build (' + (this.peerBuild || 'old') + ' vs ' + APP_BUILD + '): ask them to reload');
      if (this.o.onhello) this.o.onhello(this, m);
      return;
    }
    if (this.authed && this.o.onctl) this.o.onctl(m, this);
  }
  addLocal(key, track, stream) {
    if (this.senders.has(key)) return;
    try { this.senders.set(key, this.pc.addTrack(track, stream)); } catch (e) { console.warn(e); }
  }
  removeLocal(key) {
    const s = this.senders.get(key);
    if (!s) return;
    this.senders.delete(key);
    try { this.pc.removeTrack(s); } catch (e) { /* closed */ }
  }
  close() {
    this.closed = true; clearTimeout(this.timer);
    try { this.pc.close(); } catch (e) { /* ignore */ }
  }
}

/* ====================================================================== file transfer over a Link's 'file' channel
   ui = { row(title) -> {status(s), progress(f), actions([[label,fn,cls]]), link(url,name)}, event(kind, {name,size}) } */
const CHUNK = 32 * 1024, BLOCK = 512 * 1024, HIGH = 4 * 1024 * 1024, MAX_RX = 2 * 1024 * 1024 * 1024;
const drain = ch => new Promise(res => {
  const done = () => { ch.removeEventListener('bufferedamountlow', done); clearTimeout(t); res(); };
  const t = setTimeout(done, 500);
  ch.addEventListener('bufferedamountlow', done);
});
class Xfer {
  constructor(link, ui) {
    this.l = link; this.ui = ui; this.tx = new Map(); this.rx = new Map(); this.seq = 0;
    link.file.bufferedAmountLowThreshold = 1 << 20;
    link.file.onmessage = e => this.onData(e.data);
    link.file.onclose = () => this.abortAll('Connection closed');
  }
  ctl(o) { if (this.l.file.readyState === 'open') this.l.file.send(JSON.stringify(o)); }
  ready() { return this.l.authed && this.l.file.readyState === 'open'; }
  offer(file) {
    if (!this.ready()) { toast('Not connected to ' + (this.l.name || 'the peer') + ' yet.', 'warn'); return false; }
    const id = ++this.seq, row = this.ui.row(file.name + ' (' + fmtBytes(file.size) + ') to ' + this.l.name);
    this.tx.set(id, { file, row, state: 'offered' });
    row.status('Waiting for them to accept');
    row.actions([['Cancel', () => this.stopTx(id, 'Cancelled')]]);
    this.ctl({ t: 'offer', id, name: file.name, size: file.size, mime: file.type || 'application/octet-stream' });
    return true;
  }
  stopTx(id, why, quiet) {
    const t = this.tx.get(id);
    if (!t || t.state === 'done' || t.state === 'cancelled') return;
    t.state = 'cancelled'; t.row.status(why); t.row.actions([]);
    if (!quiet) this.ctl({ t: 'cancel', id, by: 'tx' });
  }
  failRx(id, why, quiet) {
    const r = this.rx.get(id);
    if (!r || r.state === 'done' || r.state === 'failed') return;
    r.state = 'failed'; r.chunks = []; r.row.status(why); r.row.actions([]);
    if (!quiet) this.ctl({ t: 'cancel', id, by: 'rx' });
  }
  abortAll(why) {
    for (const id of this.tx.keys()) this.stopTx(id, why, true);
    for (const id of this.rx.keys()) this.failRx(id, why, true);
  }
  async pump(id, t) {
    const ch = this.l.file;
    t.state = 'sending'; t.row.status('Sending'); t.row.actions([['Cancel', () => this.stopTx(id, 'Cancelled')]]);
    try {
      let off = 0;
      while (off < t.file.size) {
        const buf = await t.file.slice(off, off + BLOCK).arrayBuffer();
        for (let p = 0; p < buf.byteLength; p += CHUNK) {
          while (ch.bufferedAmount > HIGH) {
            if (ch.readyState !== 'open' || t.state !== 'sending') return;
            await drain(ch);
          }
          if (ch.readyState !== 'open' || t.state !== 'sending') return;
          const n = Math.min(CHUNK, buf.byteLength - p), out = new Uint8Array(4 + n);
          new DataView(out.buffer).setUint32(0, id);
          out.set(new Uint8Array(buf, p, n), 4);
          ch.send(out);
          t.row.progress((off + p + n - ch.bufferedAmount) / t.file.size);
        }
        off += buf.byteLength;
      }
      t.state = 'ending'; t.row.status('Finishing');
      this.ctl({ t: 'end', id });
    } catch (e) { this.stopTx(id, 'Failed: ' + (e.message || e)); }
  }
  onData(data) {
    if (!this.l.authed) return;
    if (typeof data !== 'string') {
      if (data.byteLength < 4) return;
      const id = new DataView(data).getUint32(0), r = this.rx.get(id);
      if (!r || r.state !== 'receiving') return;
      const payload = data.slice(4);
      if (r.got + payload.byteLength > r.size) { this.failRx(id, 'Failed: more data than announced'); return; }
      r.chunks.push(payload); r.got += payload.byteLength;
      r.row.progress(r.size ? r.got / r.size : 1);
      return;
    }
    let m;
    try { m = JSON.parse(data); } catch (e) { return; }
    if (!m || !Number.isInteger(m.id)) return;
    const id = m.id;
    if (m.t === 'offer') {
      if (this.rx.has(id) || typeof m.name !== 'string' || !Number.isFinite(m.size) || m.size < 0) return;
      const name = m.name.replace(/[\\/\0]/g, '_').slice(0, 200) || 'file';
      const row = this.ui.row(name + ' (' + fmtBytes(m.size) + ') from ' + this.l.name);
      const r = { name, size: m.size, mime: typeof m.mime === 'string' ? m.mime.slice(0, 100) : '', chunks: [], got: 0, row, state: 'offered' };
      this.rx.set(id, r);
      if (m.size > MAX_RX) { r.state = 'failed'; row.status('Too large for in-browser receive'); this.ctl({ t: 'reject', id }); return; }
      row.status('Incoming file');
      row.actions([
        ['Accept', () => {
          r.state = 'receiving'; row.status('Receiving');
          row.actions([['Cancel', () => this.failRx(id, 'Cancelled')]]);
          this.ctl({ t: 'accept', id });
        }, 'on'],
        ['Decline', () => { r.state = 'failed'; row.status('Declined'); row.actions([]); this.ctl({ t: 'reject', id }); }]
      ]);
      if (this.ui.event) this.ui.event('incoming', { name, size: m.size });
    } else if (m.t === 'accept') {
      const t = this.tx.get(id); if (t && t.state === 'offered') this.pump(id, t);
    } else if (m.t === 'reject') {
      this.stopTx(id, 'Declined', true);
    } else if (m.t === 'end') {
      const r = this.rx.get(id);
      if (!r || r.state !== 'receiving') return;
      if (r.got !== r.size) { this.failRx(id, 'Failed: size mismatch'); return; }
      const url = URL.createObjectURL(new Blob(r.chunks, { type: r.mime || 'application/octet-stream' }));
      r.chunks = []; r.state = 'done';
      r.row.progress(1); r.row.status('Received'); r.row.actions([]); r.row.link(url, r.name);
      this.ctl({ t: 'done', id });
      if (this.ui.event) this.ui.event('received', { name: r.name, size: r.size });
    } else if (m.t === 'done') {
      const t = this.tx.get(id);
      if (t) { t.state = 'done'; t.row.progress(1); t.row.status('Delivered'); t.row.actions([]); if (this.ui.event) this.ui.event('sent', { name: t.file.name, size: t.file.size }); }
    } else if (m.t === 'cancel') {
      if (m.by === 'rx') this.stopTx(id, 'Cancelled by the receiver', true); else this.failRx(id, 'Cancelled by the sender', true);
    }
  }
}
/* a transfer row inside a container element */
function xferRowIn(container) {
  return title => {
    const root = el('div', 'xfer'), top = el('div', 'top'), st = el('span'), bar = el('div', 'bar'), fill = el('i'), acts = el('div', 'row');
    top.append(el('span', null, title), st); bar.append(fill); root.append(top, bar, acts);
    container.prepend(root);
    let last = -1;
    return {
      status: s => { st.textContent = s; },
      progress: f => { const q = Math.floor(Math.max(0, Math.min(1, f)) * 200); if (q !== last) { last = q; fill.style.width = (q / 2) + '%'; } },
      actions: list => { acts.textContent = ''; for (const [label, fn, cls] of list) { const b = el('button', 'small ' + (cls || ''), label); b.onclick = fn; acts.append(b); } },
      link: (url, name) => { const a = el('a', null, 'Download'); a.href = url; a.download = name; acts.append(a); }
    };
  };
}

/* ====================================================================== telemetry (what the connection looks like, and what the other side can see) */
const blankM = () => ({ have: false, kbps: null, lost: 0, pkts: 0, lostNow: null, fps: null, w: 0, h: 0, jitter: null, codec: '', remoteLoss: null });
async function readLink(link) {
  const rep = await link.pc.getStats(), prev = link.prev, next = new Map();
  const T = { media: { audio: { in: blankM(), out: blankM() }, video: { in: blankM(), out: blankM() } }, data: { sent: 0, recv: 0, msgIn: 0, msgOut: 0 }, rtt: null, pair: null, local: null, remote: null, tr: null, cands: { local: {}, remote: {} } };
  const codecs = new Map(), want = [];
  rep.forEach(r => { if (r.type === 'codec') codecs.set(r.id, r.mimeType || ''); });
  const rtp = (dir, r) => {
    const m = T.media[r.kind || r.mediaType] && T.media[r.kind || r.mediaType][dir];
    if (!m) return;
    const bytes = (dir === 'in' ? r.bytesReceived : r.bytesSent) || 0, pk = (dir === 'in' ? r.packetsReceived : r.packetsSent) || 0;
    const lost = dir === 'in' ? Math.max(0, r.packetsLost || 0) : 0, p = prev.get(r.id);
    m.have = true; m.lost += lost; m.pkts += pk;
    if (r.frameWidth) { m.w = r.frameWidth; m.h = r.frameHeight; }
    if (r.framesPerSecond != null) m.fps = (m.fps || 0) + r.framesPerSecond;
    if (r.jitter != null) m.jitter = Math.max(m.jitter || 0, r.jitter);
    if (r.codecId) want.push([m, r.codecId]);
    next.set(r.id, { ts: r.timestamp, bytes, pk, lost });
    if (p && r.timestamp > p.ts) {
      m.kbps = (m.kbps || 0) + (bytes - p.bytes) * 8 / (r.timestamp - p.ts);
      const dl = lost - p.lost, dp = pk - p.pk;
      if (dir === 'in' && dl + dp > 0) m.lostNow = Math.max(m.lostNow || 0, dl * 100 / (dl + dp));
    }
  };
  rep.forEach(r => {
    if (r.type === 'inbound-rtp') rtp('in', r);
    else if (r.type === 'outbound-rtp') rtp('out', r);
    else if (r.type === 'remote-inbound-rtp') {
      const m = T.media[r.kind || r.mediaType];
      if (m && r.fractionLost != null) m.out.remoteLoss = r.fractionLost * 100;
      if (r.roundTripTime != null && T.rtt == null) T.rtt = r.roundTripTime * 1000;
    } else if (r.type === 'data-channel') {
      T.data.sent += r.bytesSent || 0; T.data.recv += r.bytesReceived || 0; T.data.msgOut += r.messagesSent || 0; T.data.msgIn += r.messagesReceived || 0;
    } else if (r.type === 'local-candidate') T.cands.local[r.candidateType] = (T.cands.local[r.candidateType] || 0) + 1;
    else if (r.type === 'remote-candidate') T.cands.remote[r.candidateType] = (T.cands.remote[r.candidateType] || 0) + 1;
    else if (r.type === 'transport') T.tr = r;
  });
  for (const [m, id] of want) m.codec = (codecs.get(id) || '').replace(/^(audio|video)\//, '');
  link.prev = next;
  if (T.tr && T.tr.selectedCandidatePairId) T.pair = rep.get(T.tr.selectedCandidatePairId);
  if (!T.pair) rep.forEach(r => { if (r.type === 'candidate-pair' && (r.selected || (r.nominated && r.state === 'succeeded'))) T.pair = r; });
  if (T.pair) {
    T.local = rep.get(T.pair.localCandidateId); T.remote = rep.get(T.pair.remoteCandidateId);
    if (T.pair.currentRoundTripTime != null) T.rtt = T.pair.currentRoundTripTime * 1000;
  }
  return T;
}
const isPrivAddr = a => {
  a = String(a || '').toLowerCase();
  return /^(10\.|127\.|192\.168\.|169\.254\.|172\.(1[6-9]|2\d|3[01])\.|f[cd][0-9a-f]{2}:|fe80:|::1$)/.test(a) || a.endsWith('.local');
};
/* Where does the path go? host+host (or two private addresses) = both devices are on the same local network and talk
   directly through the router/switch without the traffic leaving the building. */
function pathKind(T) {
  const l = T.local, r = T.remote;
  if (!l || !r) return null;
  const lt = l.candidateType, rt = r.candidateType, la = l.address || l.ip, ra = r.address || r.ip;
  if (lt === 'relay' || rt === 'relay') return ['Relayed through TURN', 'Not direct: a relay server forwards the traffic because the two devices could not reach each other.'];
  if ((lt === 'host' && rt === 'host') || (isPrivAddr(la) && isPrivAddr(ra))) return ['Direct, same local network (LAN)', 'Both devices are behind the same router/switch and talk straight to each other over private addresses. The traffic never leaves your local network.'];
  if (lt === 'srflx' && rt === 'srflx' && la && la === ra) return ['Direct, same public address (probably the same LAN)', 'Both devices appear on the internet with the same public IP, so they are most likely behind the same router and the traffic loops back inside it.'];
  return ['Direct through the internet (NAT traversal)', 'The two devices are on different networks and found a direct path through their routers using STUN, without a relay.'];
}
const rowsToText = (title, rows) => '== ' + title + ' ==\n' + rows.map(([k, v]) => v === null ? '\n[' + k + ']' : k + ': ' + v).join('\n') + '\n';
const candStr = c => c ? ((c.address || c.ip || '?') + ':' + (c.port != null ? c.port : '?') + ' (' + (c.candidateType || '?') + ', ' + String(c.protocol || '?').toUpperCase() + ')') : 'n/a';
const candCount = o => { const k = Object.keys(o); return k.length ? k.map(x => x + ' x' + o[x]).join(', ') : 'none'; };
function mediaRows(label, a) {
  if (!a.in.have && !a.out.have) return [];
  const rate = m => m.have ? (m.kbps != null ? fmtRate(m.kbps) : '...') : 'n/a';
  const rows = [[label, null], ['Bitrate in / out', rate(a.in) + ' / ' + rate(a.out), 'How much data per second you receive and send for this media. Video grows with resolution and motion.'],
    ['Codec', (a.in.codec || a.out.codec || 'n/a'), 'The compression format negotiated between the two browsers.']];
  if (a.in.have) {
    rows.push(['Packet loss (in)', (a.in.lostNow != null ? a.in.lostNow.toFixed(1) + '% now, ' : '') + (a.in.pkts + a.in.lost > 0 ? (a.in.lost * 100 / (a.in.pkts + a.in.lost)).toFixed(1) : '0.0') + '% total', 'Share of packets that never arrived. Above 2-3% you will hear glitches or see freezes.']);
    if (a.in.jitter != null) rows.push(['Jitter (in)', (a.in.jitter * 1000).toFixed(1) + ' ms', 'How unevenly packets arrive. High jitter makes audio choppy; the browser buffers to hide it, adding delay.']);
  }
  if (a.out.remoteLoss != null) rows.push(['Packet loss (out)', a.out.remoteLoss.toFixed(1) + '% (reported by peer)', 'Share of what you sent that the other side did not receive.']);
  if (label === 'Video') {
    const f = m => m.fps != null ? m.fps.toFixed(0) + ' fps' : '-', s = m => m.w ? m.w + 'x' + m.h : '-';
    rows.push(['Frame rate in / out', f(a.in) + ' / ' + f(a.out), 'Frames per second. Drops mean the network or CPU cannot keep up.'], ['Resolution in / out', s(a.in) + ' / ' + s(a.out), 'Picture size. The browser lowers it automatically when bandwidth is short.']);
  }
  return rows;
}
function deviceRows(d) {
  const rows = [];
  for (const k of DEVICE_KEYS) rows.push([{ browser: 'Browser', os: 'OS', screen: 'Screen', window: 'Window', lang: 'Language', tz: 'Time zone', cpu: 'Hardware', net: 'Network class' }[k], d ? d[k] : 'unknown', DEVICE_HELP[k]]);
  return rows;
}
function linkRows(link, T) {
  const pc = link.pc, rows = [['Connection', null],
    ['App version (you / them)', APP_BUILD + ' / ' + (link.peerBuild || 'unknown or old'), 'The build of this app on each side. If they differ, reload the older one: old builds cannot receive messages from people they have not added.'],
    ['State', pc.connectionState + ' / ICE ' + pc.iceConnectionState, 'Whether the direct connection is up. ICE is the procedure browsers use to find a working network path.'],
    ['Peer identity', link.o.auth ? (link.authed ? 'Verified' : 'Not verified yet') : 'Not checked (guest)', link.o.auth ? 'The peer proved it owns the key you saved for this contact, bound to this very connection, so the server cannot impersonate them.' : 'Guests in a meeting room have no account, so only encryption (not identity) is guaranteed.']];
  if (T.local || T.remote) {
    const relayed = (T.local && T.local.candidateType === 'relay') || (T.remote && T.remote.candidateType === 'relay');
    rows.push(['Network path', null],
      ['Path type', pathKind(T)[0], pathKind(T)[1]],
      ['Route', relayed ? 'Relayed through TURN' : 'Direct peer-to-peer', 'Direct means data flows straight between the two devices. Relayed means a TURN server forwards it: slower, and the relay operator sees how much traffic flows (not its content, which is encrypted).'],
      ['Your endpoint', candStr(T.local), 'Your address and port as the other side sees it. host = local network address, srflx = your public address learned through STUN, relay = an address on the TURN server.'],
      ['Peer endpoint', candStr(T.remote), 'The other side\'s address and port as seen from your device. This is what you learn about them just by connecting.'],
      ['Transport', String((T.local && T.local.protocol) || '?').toUpperCase(), 'UDP is the fast, normal choice. TCP is a fallback when UDP is blocked and adds delay.'],
      ['Candidates (you)', candCount(T.cands.local), 'Every address your browser offered for the connection, by type. Fewer types means less of your network is revealed.'],
      ['Candidates (peer)', candCount(T.cands.remote), 'Every address the other side offered.']);
  }
  rows.push(['Quality', null]);
  rows.push(['Round-trip time', T.rtt != null ? T.rtt.toFixed(0) + ' ms' : 'n/a', 'Time for a tiny packet to go to the peer and back. Under 100 ms feels instant; over 300 ms conversation becomes awkward.']);
  if (T.pair) {
    if (T.pair.availableOutgoingBitrate) rows.push(['Est. upload capacity', fmtRate(T.pair.availableOutgoingBitrate / 1000), 'The browser\'s running estimate of how much it can send on this path.']);
    rows.push(['Bytes sent / received', fmtBytes(T.pair.bytesSent || 0) + ' / ' + fmtBytes(T.pair.bytesReceived || 0), 'Total traffic on this connection since it started, including protocol overhead.']);
  }
  if (T.tr) rows.push(['Encryption', [T.tr.dtlsState, T.tr.tlsVersion && ({ FEFD: 'DTLS 1.2', FEFC: 'DTLS 1.3' }[T.tr.tlsVersion] || 'TLS ' + T.tr.tlsVersion), T.tr.dtlsCipher].filter(Boolean).join(', ') || 'n/a', 'Everything on this connection is encrypted end to end between the two browsers (DTLS).']);
  rows.push(...mediaRows('Audio', T.media.audio), ...mediaRows('Video', T.media.video));
  rows.push(['Data channels', null], ['Messages in / out', T.data.msgIn + ' / ' + T.data.msgOut, 'Chat and control messages exchanged over the connection.'], ['Bytes in / out', fmtBytes(T.data.recv) + ' / ' + fmtBytes(T.data.sent), 'Payload of chat and file data on this connection.']);
  return rows;
}
function renderKV(parent, rows) {
  parent.textContent = '';
  for (const [k, v, h] of rows) {
    if (v === null) { parent.append(el('div', 's', k)); continue; }
    parent.append(el('div', 'k', k));
    const vv = el('div', 'v', v);
    if (h) vv.append(el('small', null, h));
    parent.append(vv);
  }
}
function icard(title) {
  const c = el('div', 'icard'), kv = el('div', 'kv');
  c.append(el('h3', null, title), kv);
  return { root: c, kv };
}

/* ====================================================================== messenger application */
const M = { relayHint: {}, poke: {}, acct: null, signKey: null, pubRaw: null, ws: null, ok: false, retry: 0, stop: false, online: new Set(), links: new Map(), sel: null, roomWait: null, infoBusy: false };
const contactsOf = () => (M.acct ? D.contacts.get(M.acct.id) || [] : []);
const findContact = cid => contactsOf().find(c => c.id === cid);
const curContact = () => (M.sel ? findContact(M.sel) : null);
const wsSend = o => {
  if (M.ws && M.ws.readyState === 1) {
    if (o.type === 'signal') Log.d('sig', '>> ' + sigKind(o.data) + ' to ' + sid(o.to), o.data && o.data.candidate ? { cand: candType(o.data.candidate) } : undefined);
    else if (o.type !== 'watch') Log.d('ws', '>> ' + o.type + (o.to ? ' to ' + sid(o.to) : ''), o.mid ? { mid: sid(o.mid) } : undefined);
    M.ws.send(JSON.stringify(o)); return true;
  }
  Log.warn('ws', 'cannot send ' + o.type + ': server socket is not open');
  return false;
};
function setNet(text, cls) { const n = $('net'); n.textContent = text; n.className = 'pill' + (cls ? ' ' + cls : ''); }
function setView(v) { $('msgr').dataset.view = v; }

/* ---------- session lock: only one tab may hold the unlocked vault ---------- */
function acquireSession() {
  if (!navigator.locks) return Promise.resolve(true);
  return new Promise(res => {
    navigator.locks.request('pm-session', { ifAvailable: true }, lock => {
      res(!!lock);
      if (lock) return new Promise(() => {});  // hold until this tab goes away
    });
  });
}
function lockScreen(mode) {
  $('lock').hidden = false; $('msgr').hidden = true;
  const setup = mode === 'setup';
  $('lockPass2').hidden = !setup;
  $('lockReset').hidden = setup || mode === 'blocked';
  $('lockRemember').parentNode.hidden = mode === 'blocked';
  $('lockForm').hidden = mode === 'blocked';
  $('lockBtn').textContent = setup ? 'Create encrypted vault' : 'Unlock';
  $('lockText').textContent = mode === 'blocked'
    ? 'Private Messenger is already open in another tab or window of this browser. Only one session at a time can open your data. Close the other one (or lock it), then reload this page.'
    : setup
      ? 'Choose a passphrase. Your keys, contacts and message history are stored only in this browser, encrypted with a key derived from it. Nobody can recover it for you, and there is no server account.'
      : 'Enter your passphrase to decrypt the data stored in this browser.';
  setTimeout(() => $('lockPass').focus(), 30);
  $('lockForm').onsubmit = async e => {
    e.preventDefault();
    const p = $('lockPass').value, err = $('lockErr');
    err.textContent = '';
    if (setup) {
      if (p.length < 8) { err.textContent = 'Use at least 8 characters.'; return; }
      if (p !== $('lockPass2').value) { err.textContent = 'The two passphrases differ.'; return; }
    } else if (!p) return;
    $('lockBtn').disabled = true; err.textContent = 'Working...';
    try {
      if (setup) await Vault.setup(p);
      else if (!(await Vault.unlock(p))) { err.textContent = 'Wrong passphrase.'; $('lockBtn').disabled = false; return; }
    } catch (x) { err.textContent = 'Failed: ' + (x.message || x); $('lockBtn').disabled = false; return; }
    $('lockPass').value = ''; $('lockPass2').value = ''; err.textContent = '';
    try { sessionStorage.removeItem('pm-locked'); } catch (x) { /* ignore */ }
    try { await Vault.remember($('lockRemember').checked); } catch (x) { /* cannot keep keys here: just ask next time */ }
    await afterUnlock();
  };
  $('lockReset').onclick = async () => {
    if (!(await confirmBox('Erase everything?', 'This deletes all accounts, contacts and messages stored in this browser. It cannot be undone. Export a backup first if you can.', 'Erase all'))) return;
    await Vault.wipe(); location.reload();
  };
}
async function afterUnlock() {
  await loadAll();
  applySettings();
  await loadIce();
  setInterval(loadIce, 30 * 60 * 1000);
  $('lock').hidden = true; $('msgr').hidden = false;
  ensurePersist().then(updateStoreBar);
  Vault.selfTest().then(err => { if (err) { $('saveMsg').textContent = 'This browser cannot save your data: ' + err + '. Accounts you create would be LOST on restart. Please send the diagnostics file (Settings > Diagnostics).'; $('saveBar').hidden = false; } });
  try { localStorage.setItem('pm-vault', '1'); } catch (e) { /* storage blocked */ }
  renderAccounts(); renderContacts(); renderConv(); renderInfo();
  const first = D.accounts.find(a => a.id === D.settings.last) || D.accounts[0];
  if (first) await selectAccount(first.id);
  armIdle();
  setInterval(refreshInfo, 1000);
  updateNotiBar();
  if (ADD_PENDING) { const c = ADD_PENDING; ADD_PENDING = null; setTimeout(() => promptAdd(c), 600); }
}
/* Is the browser promising to keep our data? Chrome only says yes for sites that are installed, bookmarked, much used or
   allowed to show notifications; private/guest windows and "clear site data on exit" delete it whatever we do. */
async function storageHealth() {
  const h = { origin: location.origin, secure: window.isSecureContext, persisted: null, quotaMB: null, usedKB: null, smallQuota: false };
  try { if (navigator.storage && navigator.storage.persisted) h.persisted = await navigator.storage.persisted(); } catch (e) { /* unsupported */ }
  try { const e = await navigator.storage.estimate(); h.quotaMB = Math.round(e.quota / 1048576); h.usedKB = Math.round(e.usage / 1024); h.smallQuota = e.quota < 300 * 1048576; } catch (e) { /* unsupported */ }
  return h;
}
async function ensurePersist() {
  let ok = false;
  try { ok = !!(navigator.storage && navigator.storage.persist && ((await navigator.storage.persisted()) || (await navigator.storage.persist()))); } catch (e) { /* ignore */ }
  const h = await storageHealth();
  (ok ? Log.i : Log.warn).call(Log, 'storage', ok ? 'persistent storage granted' : 'persistent storage NOT granted: the browser may delete this data', h);
  if (h.smallQuota) Log.warn('storage', 'very small storage quota: this looks like a private/guest window, where everything is deleted when it closes', h);
  return ok;
}
async function updateStoreBar(ok) {
  let hidden = false;
  try { hidden = !!sessionStorage.getItem('pm-store-dismissed'); } catch (e) { /* ignore */ }
  const h = await storageHealth(), risky = ok === false || h.smallQuota;
  $('storeBar').hidden = !risky || hidden;
  if (risky) $('storeMsg').textContent = h.smallQuota ? 'This looks like a private or guest window: everything saved here is deleted when it closes. Use a normal window, or export a backup.'
    : 'Your browser has not (yet) promised to keep this data permanently. This is normal for new sites, and your data IS being saved. Chrome grants the promise itself, for installed or often-used sites; private windows, "clear site data on exit" and cleaner extensions can still delete it. Export a backup now and then.';
}
$('storeFix').onclick = async () => {
  try { if ('Notification' in window && Notification.permission === 'default') await Notification.requestPermission(); } catch (e) { /* ignore */ }
  const ok = await ensurePersist(); toast(ok ? 'This browser will now keep your data.' : 'The browser did not agree: Chrome decides this itself (installed or often-used sites get it). Your data is still saved normally; export a backup now and then.', ok ? undefined : 'warn'); updateNotiBar(); updateStoreBar(ok); pushSetup();
};
$('storeBackup').onclick = () => exportAll();
$('saveExport').onclick = () => exportAll();
$('storeNo').onclick = () => { try { sessionStorage.setItem('pm-store-dismissed', '1'); } catch (e) { /* ignore */ } $('storeBar').hidden = true; };
$('staleBtn').onclick = async () => { try { for (const k of await caches.keys()) await caches.delete(k); const rs = await navigator.serviceWorker.getRegistrations(); for (const r of rs) await r.update(); } catch (e) { /* ignore */ } location.reload(); };
/* Unread messages: the tab icon gets a red badge with the number, the title shows "(n)", and installed apps get an app
   badge. All of it clears as soon as the chat is opened and seen. */
const baseIcon = { img: null };
function setFavicon(n) {
  const old = document.querySelector('link[rel~="icon"]'), link = document.createElement('link');
  link.rel = 'icon';
  if (!n) { link.type = 'image/svg+xml'; link.href = '/icon.svg'; }
  else {
    const cv = document.createElement('canvas'); cv.width = cv.height = 64;
    const x = cv.getContext('2d');
    x.fillStyle = '#0f1115'; x.beginPath(); x.roundRect ? x.roundRect(0, 0, 64, 64, 14) : x.rect(0, 0, 64, 64); x.fill();
    x.fillStyle = '#2dd4bf'; x.beginPath(); x.arc(30, 34, 22, 0, 7); x.fill();
    x.fillStyle = '#0f1115'; x.fillRect(18, 26, 24, 14); x.beginPath(); x.moveTo(24, 40); x.lineTo(24, 47); x.lineTo(31, 40); x.fill();
    x.fillStyle = '#ef4444'; x.beginPath(); x.arc(46, 18, 17, 0, 7); x.fill();
    x.lineWidth = 3; x.strokeStyle = '#0f1115'; x.stroke();
    x.fillStyle = '#fff'; x.font = 'bold 22px system-ui, sans-serif'; x.textAlign = 'center'; x.textBaseline = 'middle';
    x.fillText(n > 9 ? '9+' : String(n), 46, 19);
    link.type = 'image/png'; link.href = cv.toDataURL('image/png');
  }
  if (old) old.remove();
  document.head.append(link);
}
const unreadTotal = () => (M.acct ? contactsOf().reduce((a, c) => a + (c.unread || 0), 0) : 0);
/* While anything is unread, repeat a short sound (and, if the page is hidden, the system notification) at the configured interval. */
const Remind = {
  t: null, every: 0,
  sync(n) {
    const on = n > 0 && D.settings.repeat !== false, ms = Math.max(1, Math.min(600, Math.round(+D.settings.repeatSec) || 120)) * 1000;
    if (!on) { if (this.t) { clearInterval(this.t); this.t = null; Log.d('remind', 'stopped (nothing unread, or switched off)'); } return; }
    if (this.t && this.every === ms) return;
    clearInterval(this.t); this.every = ms; this.t = setInterval(() => this.fire(), ms);
    Log.i('remind', 'repeating every ' + ms / 1000 + 's while messages are unread', { unread: n });
  },
  fire() {
    const n = unreadTotal();
    if (!n) { this.sync(0); return; }
    Log.i('remind', 'reminder', { unread: n, pageVisible: document.visibilityState === 'visible' });
    Ring.blip();
    if (document.visibilityState !== 'visible' && D.settings.notify !== false && 'Notification' in window && Notification.permission === 'granted' && 'serviceWorker' in navigator) {
      navigator.serviceWorker.ready.then(r => r.showNotification('Private Messenger', { body: n + ' unread message' + (n > 1 ? 's' : ''), tag: 'pm-remind', icon: '/icon-192.png', badge: '/icon-192.png', renotify: true })).catch(() => {});
    }
  }
};
let lastBadge = -1;
function updateBadge() {
  const n = unreadTotal();
  Remind.sync(n);
  if (!Ring.base) document.title = (n ? '(' + n + ') ' : '') + 'Private Messenger';
  if (n === lastBadge) return;
  lastBadge = n;
  setFavicon(n);
  try { if (navigator.setAppBadge) { if (n) navigator.setAppBadge(n); else navigator.clearAppBadge(); } } catch (e) { /* not supported */ }
  Log.d('badge', 'unread total ' + n);
  try { if (navigator.serviceWorker && navigator.serviceWorker.controller) navigator.serviceWorker.controller.postMessage({ t: 'badge', n }); } catch (e) { /* no worker */ }
}
/* ---------- storage diagnostics ----------
   Canaries: tiny markers written to every kind of browser storage at each start. At the next start we see exactly
   which kinds survived, which tells apart "the browser cleared everything on exit", "only IndexedDB was removed",
   "a new/private profile" and so on. The report file (Save diagnostics file) holds the evidence; it contains counts and
   settings only: no keys, passphrases, names or message text. */
const CAN = 'pm-canary';
async function canaryRead() {
  const r = {};
  try { r.localStorage = localStorage.getItem(CAN); } catch (e) { r.localStorage = 'ERR ' + e.name; }
  try { r.sessionStorage = sessionStorage.getItem(CAN); } catch (e) { r.sessionStorage = 'ERR ' + e.name; }
  try { const m = /(?:^|; )pm_canary=([^;]*)/.exec(document.cookie); r.cookie = m ? m[1] : null; } catch (e) { r.cookie = 'ERR ' + e.name; }
  r.indexedDB = await new Promise(res => {
    try {
      const q = indexedDB.open(CAN, 1);
      q.onupgradeneeded = () => q.result.createObjectStore('k');
      q.onsuccess = () => { const db = q.result, g = db.transaction('k').objectStore('k').get('t'); g.onsuccess = () => { db.close(); res(g.result || null); }; g.onerror = () => { db.close(); res('ERR'); }; };
      q.onerror = () => res('ERR ' + (q.error && q.error.name)); q.onblocked = () => res('ERR blocked');
    } catch (e) { res('ERR ' + e.name); }
  });
  r.cacheStorage = await (async () => { try { if (!window.caches) return 'n/a'; if (!(await caches.has(CAN))) return null; const m = await (await caches.open(CAN)).match('/__canary'); return m ? await m.text() : null; } catch (e) { return 'ERR ' + e.name; } })();
  return r;
}
async function canaryWrite() {
  const t = String(Date.now());
  try { localStorage.setItem(CAN, t); } catch (e) { /* blocked */ }
  try { sessionStorage.setItem(CAN, t); } catch (e) { /* blocked */ }
  try { document.cookie = 'pm_canary=' + t + '; max-age=31536000; path=/; SameSite=Strict' + (location.protocol === 'https:' ? '; Secure' : ''); } catch (e) { /* blocked */ }
  try { await new Promise(res => { const q = indexedDB.open(CAN, 1); q.onupgradeneeded = () => q.result.createObjectStore('k'); q.onsuccess = () => { const db = q.result, tx = db.transaction('k', 'readwrite'); tx.objectStore('k').put(t, 't'); tx.oncomplete = () => { db.close(); res(); }; tx.onerror = tx.onabort = () => { db.close(); res(); }; }; q.onerror = () => res(); }); } catch (e) { /* blocked */ }
  try { if (window.caches) await (await caches.open(CAN)).put('/__canary', new Response(t)); } catch (e) { /* blocked */ }
}
const Diag = {
  KEY: 'pm-diag', boot: null, last: null, timer: null,
  load() { try { const d = JSON.parse(localStorage.getItem(this.KEY) || 'null'); if (d && Array.isArray(d.boots)) return d; } catch (e) { /* none */ } return { boots: [], exits: [], log: [] }; },
  save(d) { try { localStorage.setItem(this.KEY, JSON.stringify(d)); return true; } catch (e) { return false; } }
};
const alive = v => v !== null && v !== undefined && v !== 'n/a' && !String(v).startsWith('ERR');
async function diagBoot() {
  const prev = await canaryRead(), d = Diag.load();
  let vaultDb = null;
  try { if (indexedDB.databases) vaultDb = (await indexedDB.databases()).some(x => x.name === 'pm-vault'); } catch (e) { /* unsupported */ }
  const nav = (performance.getEntriesByType && performance.getEntriesByType('navigation')[0]) || {};
  const e = { t: new Date().toISOString(), build: APP_BUILD, origin: location.origin, navType: nav.type || '?', wasDiscarded: !!document.wasDiscarded,
    survived: Object.fromEntries(Object.entries(prev).map(([k, v]) => [k, alive(v) ? 'yes' : (v === null ? 'NO' : String(v))])), vaultDatabaseExists: vaultDb, previousBoots: d.boots.length };
  d.boots.push(e); if (d.boots.length > 40) d.boots.splice(0, d.boots.length - 40);
  Diag.save(d); Diag.boot = e;
  // sessionStorage is meant to vanish with the browser session, and browsers write Cache Storage lazily (a quick close can miss it): both are listed but not judged
  const sv = Object.entries(e.survived).filter(([k]) => k !== 'sessionStorage' && k !== 'cacheStorage');
  const lost = sv.filter(([, v]) => v === 'NO').map(([k]) => k), kept = sv.filter(([, v]) => v === 'yes').map(([k]) => k);
  (d.boots.length > 1 && lost.length ? Log.err : Log.i).call(Log, 'diag', 'start #' + d.boots.length + ': earlier markers survived in [' + (kept.join(', ') || 'nothing') + '], MISSING from [' + (lost.join(', ') || 'nothing') + ']', e);
  await canaryWrite();
  return e;
}
const quickCounts = () => {
  let contacts = 0, convs = 0, msgs = 0, pending = 0;
  for (const l of D.contacts.values()) { contacts += l.length; pending += l.filter(c => c.pending).length; }
  for (const c of D.convs.values()) { convs++; msgs += c.msgs.length; }
  return { unlocked: !!Vault.aes, accounts: D.accounts.length, contacts, pendingRequests: pending, conversations: convs, messages: msgs, settingsKeys: Object.keys(D.settings).length };
};
async function idbDump() {
  const out = { databases: null, vault: Vault.db ? null : 'not open' };
  try { if (indexedDB.databases) out.databases = (await indexedDB.databases()).map(x => x.name + ' v' + x.version); } catch (e) { /* unsupported */ }
  const db = Vault.db;
  if (!db) return out;
  const one = (name, keys) => new Promise(res => { try { const st = db.transaction(name).objectStore(name), r = keys ? st.getAllKeys() : st.getAll(); r.onsuccess = () => { if (keys) return res(r.result.map(String)); let bytes = 0; for (const x of r.result) if (x && x.ct) bytes += x.ct.byteLength + (x.iv ? x.iv.byteLength : 0); res({ records: r.result.length, encryptedBytes: bytes }); }; r.onerror = () => res('ERR'); } catch (e) { res('ERR ' + e.name); } });
  out.vault = { metaRecords: await one('meta', true), data: await one('data', false) };
  return out;
}
async function diagStats() {
  const s = { time: new Date().toISOString(), build: APP_BUILD, quick: quickCounts() };
  s.storage = await storageHealth();
  try { const e = await navigator.storage.estimate(); s.usageDetails = e.usageDetails || null; } catch (e) { /* unsupported */ }
  s.idb = await idbDump();
  try { s.localStorageKeys = Object.fromEntries(Object.keys(localStorage).map(k => [k, (localStorage.getItem(k) || '').length])); } catch (e) { s.localStorageKeys = 'ERR ' + e.name; }
  try { s.sessionStorageKeys = Object.keys(sessionStorage); } catch (e) { s.sessionStorageKeys = 'ERR ' + e.name; }
  try { s.cookieNames = document.cookie ? document.cookie.split('; ').map(c => c.split('=')[0]) : []; } catch (e) { s.cookieNames = 'ERR'; }
  try { s.caches = window.caches ? await caches.keys() : 'n/a'; } catch (e) { s.caches = 'ERR ' + e.name; }
  try { s.serviceWorkers = navigator.serviceWorker ? (await navigator.serviceWorker.getRegistrations()).length : 'n/a'; } catch (e) { s.serviceWorkers = 'ERR'; }
  Diag.last = s;
  return s;
}
function diagExit(reason) {  // synchronous on purpose: runs while the page is closing
  try {
    const d = Diag.load();
    d.exits.push({ t: new Date().toISOString(), reason, quick: quickCounts(), lastFullStats: Diag.last ? { time: Diag.last.time, idb: Diag.last.idb && Diag.last.idb.vault, storage: Diag.last.storage } : null });
    if (d.exits.length > 40) d.exits.splice(0, d.exits.length - 40);
    d.log = Log.buf.slice(-120);
    Diag.save(d);
    Log.i('diag', 'exit (' + reason + ') local data statistics', quickCounts());
  } catch (e) { /* ignore */ }
}
async function diagReport() {
  const stats = await diagStats(), d = Diag.load(), lines = [];
  const J = o => JSON.stringify(o, null, 1);
  lines.push('PRIVATE MESSENGER DIAGNOSTICS', 'generated: ' + new Date().toString(), 'build: ' + APP_BUILD, '');
  lines.push('== Environment ==', 'userAgent: ' + navigator.userAgent, 'brands: ' + (navigator.userAgentData ? navigator.userAgentData.brands.map(b => b.brand + ' ' + b.version).join(', ') : 'n/a'),
    'platform: ' + navigator.platform, 'language: ' + navigator.language, 'timezone: ' + Intl.DateTimeFormat().resolvedOptions().timeZone, 'origin: ' + location.origin, 'secureContext: ' + window.isSecureContext,
    'standalonePWA: ' + matchMedia('(display-mode: standalone)').matches, 'cookiesEnabled: ' + navigator.cookieEnabled, 'notificationPermission: ' + (window.Notification ? Notification.permission : 'n/a'), 'serviceWorker: ' + (SWI.ok ? 'registered ' + SWI.scope : 'NOT registered ' + (SWI.err || '(not yet)')), 'pushStatus: ' + (await pushStatus()), 'visibility: ' + document.visibilityState, '');
  lines.push('== Verdict ==');
  const prevExit = d.exits.length ? d.exits[d.exits.length - 1] : null, b = Diag.boot;
  if (b && b.previousBoots > 0) {
    const pers = Object.entries(b.survived).filter(([k]) => k !== 'sessionStorage' && k !== 'cacheStorage');
    const lost = pers.filter(([, v]) => v === 'NO').map(([k]) => k), kept = pers.filter(([, v]) => v === 'yes').map(([k]) => k);
    lines.push('Earlier start markers that SURVIVED in this browser: ' + (kept.join(', ') || 'none'), 'Earlier start markers that are MISSING: ' + (lost.join(', ') || 'none'));
    if (lost.length && kept.length) lines.push('=> the browser removed SOME kinds of site data but not others (selective cleaning: an extension or a per-type setting).');
    else if (lost.length && !kept.length) lines.push('=> ALL site data of this site was removed since the last start (clear-on-exit setting, private/guest window, cleaner extension or "Clear browsing data").');
    else lines.push('=> storage survived the restart.');
    if (b.vaultDatabaseExists === false) lines.push('=> the vault database "pm-vault" is MISSING although this browser held one before.');
  } else lines.push('No earlier start is recorded in this browser profile. If this app was used here before, the browser wiped ALL site data of this site (clear-on-exit setting, private/guest window, cleaner extension): nothing was left to compare. If it is really the first start, ignore this.');
  if (prevExit) lines.push('Statistics at the LAST exit (' + prevExit.t + ', ' + prevExit.reason + '): ' + J(prevExit.quick).replace(/\s+/g, ' '), 'Statistics NOW: ' + J(stats.quick).replace(/\s+/g, ' '));
  const recs = stats.idb && stats.idb.vault && stats.idb.vault.data ? stats.idb.vault.data.records : null;
  if (stats.quick.unlocked && stats.quick.accounts > 0 && recs === 0) lines.push('=> PROBLEM: ' + stats.quick.accounts + ' account(s) exist in memory but the encrypted vault store has 0 records: WRITES TO THE VAULT ARE FAILING in this browser.');
  if (Vault.errors.length) lines.push('=> save errors this session:', ...Vault.errors);
  lines.push('', '== Storage now ==', J(stats), '', '== Start history (oldest first) ==', J(d.boots), '', '== Exit history (oldest first) ==', J(d.exits), '',
    '== Log tail from the previous session ==', (d.log || []).join('\n'), '', '== Log of this session ==', Log.text());
  return lines.join('\n');
}
async function saveDiag() {
  const txt = await diagReport(), t = new Date(), nm = 'pm-diagnostics-' + t.getFullYear() + pad2(t.getMonth() + 1) + pad2(t.getDate()) + '-' + pad2(t.getHours()) + pad2(t.getMinutes()) + '.txt';
  download(nm, txt, 'text/plain'); toast('Saved ' + nm + '. It has counts and settings only, no keys, passphrases or message text.');
}
$('lockDiag').onclick = () => saveDiag();
window.addEventListener('pagehide', () => diagExit('pagehide'));
window.addEventListener('beforeunload', () => diagExit('beforeunload'));
document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'hidden') { diagExit('hidden'); diagStats(); } });
function updateNotiBar() {
  const need = 'Notification' in window && Notification.permission === 'default' && !updateNotiBar.hidden;
  $('notiBar').hidden = !need;
}
$('notiOn').onclick = async () => {
  Ring.unlock();
  try { const p = await Notification.requestPermission(); if (p === 'granted') { D.settings.notify = true; saveSettings(); toast('Notifications are on.'); pushSetup(); } } catch (e) { /* unsupported */ }
  updateNotiBar();
};
$('notiNo').onclick = () => { updateNotiBar.hidden = true; updateNotiBar(); };
function applySettings() {
  const s = D.settings;
  Log.on = s.log !== false;
  if (typeof Remind !== 'undefined') Remind.sync(unreadTotal());
  document.documentElement.dataset.theme = s.theme;
  document.documentElement.style.setProperty('--fs', Math.max(11, Math.min(22, +s.font || 14)) + 'px');
  armIdle();
}
let idleTimer = null;
function armIdle() {
  clearTimeout(idleTimer);
  const min = +D.settings.autoLock;
  if (!min || $('msgr').hidden) return;
  idleTimer = setTimeout(lockNow, min * 60000);
}
/* Locking asks for the passphrase again in this browser session even if the keys are remembered; the flag lives in
   sessionStorage, so it ends with the browser session (a restart opens the remembered vault again). */
async function lockNow() { try { await Vault.flushAll(); } catch (e) { /* ignore */ } try { sessionStorage.setItem('pm-locked', '1'); } catch (e) { /* ignore */ } location.reload(); }
for (const ev of ['pointerdown', 'keydown', 'wheel', 'touchstart']) window.addEventListener(ev, () => { if (!$('msgr').hidden) armIdle(); }, { passive: true });
window.addEventListener('pagehide', () => { Vault.flushAll(); });
document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'hidden' && Vault.aes) Vault.flushAll(); });

/* ---------- accounts ---------- */
function renderAccounts() {
  const box = $('accts'); box.textContent = '';
  if (!D.accounts.length) box.append(el('div', 'dim', 'No accounts yet. Generate one, or drop an exported account file below.'));
  for (const a of D.accounts) {
    const row = el('div', 'item' + (M.acct && M.acct.id === a.id ? ' sel' : '')), nm = el('div', 'nm');
    nm.append(document.createTextNode(a.name), el('span', 'sub', 'ID ' + a.id.slice(0, 12) + '...'));
    const more = el('button', 'small', '...');
    more.title = 'Account options';
    more.onclick = e => { e.stopPropagation(); accountMenu(a); };
    row.append(nm, more);
    row.onclick = () => selectAccount(a.id);
    box.append(row);
  }
}
async function addAccount(acct) {
  D.accounts.push(acct); D.contacts.set(acct.id, []);
  try { await Promise.all([saveAccounts(), saveContacts(acct.id)]); } catch (e) { /* reported by the vault */ }
  if (Vault.failing) toast('This account could NOT be saved in this browser yet. Export it now (the ... menu) or it is lost on restart.', 'error');
  renderAccounts();
  if (!M.acct) await selectAccount(acct.id);
}
$('btnGen').onclick = async () => {
  const r = await ask('New account', [{ key: 'name', label: 'Display name', ph: 'e.g. Alex', check: v => v.trim() ? '' : 'Enter a name' }], 'Generate keys',
    'A key pair is created here in your browser. The public half identifies you to contacts; the private half never leaves this device unless you export it.');
  if (!r) return;
  addAccount(await genAccount(r.name.trim().slice(0, 40)));
};
async function selectAccount(id) {
  const a = D.accounts.find(x => x.id === id);
  if (!a) return;
  stopServer();
  M.acct = a; M.sel = null;
  D.settings.last = id; saveSettings();
  M.signKey = await crypto.subtle.importKey('jwk', { ...a.priv, ext: true }, ECP, false, ['sign']);
  M.pubRaw = rawFromJwk(a.priv);
  renderAccounts(); renderContacts(); renderConv(); renderInfo();
  startServer();
}
function accountMenu(a) {
  modal('Account: ' + a.name, (body, close) => {
    body.append(el('p', 'dim', 'ID: ' + groups(a.id)));
    const acts = el('div', 'acts');
    const add = (label, fn, cls) => { const b = el('button', cls || '', label); b.onclick = () => { close(); fn(); }; acts.append(b); };
    add('Rename', async () => { const r = await ask('Rename account', [{ key: 'n', label: 'Name', value: a.name, check: v => v.trim() ? '' : 'Enter a name' }]); if (r) { a.name = r.n.trim().slice(0, 40); saveAccounts(); renderAccounts(); } });
    add('Copy contact code', () => copyText(makeCode(a), 'Contact code copied. Send it to people who should be able to add you.'));
    add('Export account file', () => exportAccount(a));
    add('Delete', async () => {
      if (!(await confirmBox('Delete account?', 'The key pair, its contacts and its message history are removed from this browser. Without an export nobody can restore this identity.', 'Delete'))) return;
      await deleteAccount(a);
    }, 'danger');
    body.append(acts);
  });
}
async function deleteAccount(a) {
  if (M.acct === a) { stopServer(); M.acct = null; M.sel = null; }
  for (const c of D.contacts.get(a.id) || []) { D.convs.delete(convKey(a.id, c.id)); await Vault.remove('conv:' + convKey(a.id, c.id)); }
  D.contacts.delete(a.id); await Vault.remove('contacts:' + a.id);
  D.accounts = D.accounts.filter(x => x !== a); saveAccounts();
  renderAccounts(); renderContacts(); renderConv(); renderInfo();
  if (D.accounts[0]) selectAccount(D.accounts[0].id);
}

/* ---------- rendezvous server connection ---------- */
function stopServer() {
  M.stop = true; M.ok = false; clearInterval(M.tick);
  clearTimeout(M.retryTimer);
  for (const cid of Array.from(M.links.keys())) dropLink(cid);
  M.online.clear();
  if (M.ws) { const w = M.ws; M.ws = null; try { w.close(); } catch (e) { /* ignore */ } }
  setNet('offline');
}
const RELAY_AFTER_MS = 3000;  // an online contact whose direct channel is still not up after this long gets the server relay
function relayTick() {
  if (!M.acct || !M.ok) return;
  const now = Date.now();
  for (const c of contactsOf()) {
    if (directUp(c.id)) continue;
    const first = getConv(M.acct.id, c.id).msgs.find(m => m.dir === 'out' && m.st === 'pending' && !m.q);
    if (first && (!M.online.has(c.id) || now - first.ts >= RELAY_AFTER_MS)) pumpQueue(c.id);
  }
  stuckCheck();
}
function startServer() {
  if (!M.acct) return;
  M.stop = false; M.retry = 0; connectServer();
  clearInterval(M.tick); M.tick = setInterval(relayTick, 2000);
}
function connectServer() {
  if (M.stop || !M.acct) return;
  Log.i('ws', 'connecting to server', { attempt: M.retry + 1 });
  const ws = new WebSocket(wsUrl('/ws'));
  M.ws = ws; setNet('connecting', 'warn');
  ws.onmessage = e => { if (ws !== M.ws) return; let m; try { m = JSON.parse(e.data); } catch (x) { return; } if (m && typeof m === 'object') onServer(m); };
  ws.onopen = () => { M.retry = 0; Log.i('ws', 'socket open'); };
  ws.onclose = e => {
    if (ws !== M.ws) return;
    Log.warn('ws', 'socket closed', { code: e.code, clean: e.wasClean });
    M.ok = false; M.online.clear();
    for (const cid of Array.from(M.links.keys())) dropLink(cid);
    setNet('offline', 'bad'); renderContacts(); refreshHeader();
    if (!M.stop) M.retryTimer = setTimeout(connectServer, Math.min(15000, 1000 * Math.pow(2, M.retry++)));
  };
}
async function onServer(m) {
  if (m.type === 'signal') Log.d('sig', '<< ' + sigKind(m.data) + ' from ' + sid(m.from), m.data && m.data.candidate ? { cand: candType(m.data.candidate) } : undefined);
  else if (m.type === 'presence') Log.i('presence', sid(m.id) + (m.online ? ' came ONLINE' : ' went OFFLINE'));
  else if (m.type === 'online') Log.i('presence', 'online now', { contacts: (m.ids || []).map(sid) });
  else if (m.type !== 'challenge') Log.d('ws', '<< ' + m.type + (m.reason ? ' (' + m.reason + ')' : '') + (m.mid ? ' ' + sid(m.mid) : '') + (m.items ? ' x' + m.items.length : ''));
  switch (m.type) {
    case 'challenge': {
      const sig = new Uint8Array(await crypto.subtle.sign(ECS, M.signKey, te.encode('pm-auth-v1|' + m.nonce)));
      Log.i('ws', 'client build ' + APP_BUILD);
      wsSend({ type: 'auth', pub: b64u.enc(M.pubRaw), sig: b64u.enc(sig), build: APP_BUILD });
      break;
    }
    case 'ready':
      M.ok = true; setNet('online', 'ok'); Log.i('ws', 'authenticated as ' + sid(m.id) + ', watching ' + contactsOf().length + ' contacts'); sendWatch(); loadIce().then(pushSetup); break;
    case 'online':
      M.online = new Set((m.ids || []).filter(i => typeof i === 'string')); afterPresence(); break;
    case 'presence':
      if (typeof m.id === 'string') { if (m.online) M.online.add(m.id); else M.online.delete(m.id); afterPresence(); }
      break;
    case 'signal': onSignalFrom(m.from, m.data || {}); break;
    case 'queued': (async () => {
      const by = {};
      for (const it of Array.isArray(m.items) ? m.items : []) {
        if (!it || typeof it.from !== 'string' || typeof it.blob !== 'string') continue;
        try { const id = await queueOpen(it.from, it.blob); Log.i('queue', 'received from server: ' + (id ? 'opened ' + sid(id) : 'REJECTED (unknown sender or bad signature)') + ' from ' + sid(it.from)); if (id) (by[it.from] = by[it.from] || []).push(id); } catch (e) { Log.err('queue', 'could not decrypt an item from ' + sid(it.from), { err: String(e && e.message || e) }); }
      }
      for (const [f, mids] of Object.entries(by)) { Log.i('queue', 'confirming ' + mids.length + ' to ' + sid(f)); wsSend({ type: 'qack', to: f, mids }); }  // lets the sender show "delivered"
    })(); break;
    case 'push-result': clearTimeout(M.ptTimer); Log.i('push', 'test: ' + m.result); toast('Push test: ' + m.result, /accepted/.test(m.result) ? undefined : 'warn'); break;
    case 'queue-ok': case 'queue-full': { const w = qwait.get(m.mid); if (w) w(m.type === 'queue-ok' ? 'ok' : (m.reason || 'full')); break; }
    case 'qack': {
      if (typeof m.from !== 'string' || !M.acct || !findContact(m.from) || !Array.isArray(m.mids)) break;
      const ids = new Set(m.mids);
      for (const msg of getConv(M.acct.id, m.from).msgs) if (msg.dir === 'out' && ids.has(msg.id)) markDelivered(m.from, msg);
      break;
    }
    case 'undeliverable': Log.warn('sig', 'server says ' + sid(m.to) + ' is not online: signalling not delivered'); M.online.delete(m.to); dropLink(m.to); afterPresence(); break;
    case 'room': if (M.roomWait) { clearTimeout(M.roomWait.t); const u = location.origin + '/r/' + m.id; if (typeof m.host === 'string') hostKeys[u] = m.host; M.roomWait.res(u); M.roomWait = null; } break;
    case 'replaced':
      M.stop = true; setNet('signed in elsewhere', 'bad');
      toast('This account connected from another place, so this session went offline. Reload to reconnect.', 'warn'); break;
    case 'error':
      if (M.roomWait) { clearTimeout(M.roomWait.t); M.roomWait.rej(new Error(m.reason)); M.roomWait = null; }
      else toast('Server: ' + m.reason, 'error');
      break;
  }
}
function sendWatch() { if (M.ok) wsSend({ type: 'watch', ids: contactsOf().map(c => c.id) }); }
function afterPresence() {
  for (const c of contactsOf()) {
    if (M.online.has(c.id)) kick(c.id);
    else { if (M.links.has(c.id)) dropLink(c.id); pumpQueue(c.id); }
  }
  renderContacts(); refreshHeader();
}
/* Make sure a connection attempt is under way to an online contact. The side with the lower ID sends the offer.
   The other side NEVER starts one itself (two simultaneous offers collide and can stall both): it waits, and if no
   offer shows up (e.g. the contact had not added us yet when it was sent) it pokes the lower side to start again. */
function kick(cid, fast) {
  if (!M.ok || !M.online.has(cid) || M.links.has(cid)) return;
  if (M.acct.id < cid) { Log.i('link:' + sid(cid), 'we have the lower ID: starting the connection (offer)'); ensureLink(cid, true); return; }
  Log.d('link:' + sid(cid), 'higher ID: waiting for their offer, will poke ' + (fast ? 'soon' : 'in 1s'));
  clearTimeout(M.poke[cid]);
  M.poke[cid] = setTimeout(() => {
    if (!M.ok || !M.online.has(cid) || M.links.has(cid)) return;
    Log.i('link:' + sid(cid), 'no offer arrived: poking them to start');
    wsSend({ type: 'signal', to: cid, data: { poke: 1 } });
    M.poke[cid] = setTimeout(() => kick(cid), 4000);  // keep asking until a connection exists (the poke can be lost)
  }, fast ? 150 : 1000);
}
const hostKeys = {};  // room url -> host key (memory only; lets the creator end the meeting for everyone)
function createRoom() {
  return new Promise((res, rej) => {
    if (!M.ok) { rej(new Error('Not connected to the server')); return; }
    if (M.roomWait) { rej(new Error('Busy')); return; }
    M.roomWait = { res, rej, t: setTimeout(() => { if (M.roomWait) { M.roomWait = null; rej(new Error('Timed out')); } }, 8000) };
    wsSend({ type: 'create-room' });
  });
}

/* ---------- links to contacts ---------- */
function ensureLink(cid, initiator, stranger) {
  if (M.links.has(cid)) return M.links.get(cid);
  const c = findContact(cid) || (stranger ? { name: 'a new contact', pub: null } : null), a = M.acct;
  if (!c || !M.ok) return null;
  const link = new Link(cid, {
    initiator, polite: a.id > cid, name: c.name, relayOnly: D.settings.relayOnly, myName: () => a.name,
    auth: { key: M.signKey, pubRaw: M.pubRaw, peerPub: c.pub },
    signal: d => wsSend({ type: 'signal', to: cid, data: d }),
    onstate: () => { renderContacts(); refreshHeader(); },
    ongiveup: () => {
      toast('Cannot reach ' + c.name + ' directly. A strict NAT or firewall is probably in the way; the server needs a TURN relay.', 'error');
      dropLink(cid); setTimeout(() => { if (M.acct === a) kick(cid); }, 30000);
    },
    onStranger: (l, m) => adoptStranger(cid, m.pub, m.name),
    onReject: () => dropLink(cid),
    onNoPath: () => { M.relayHint[cid] = Date.now(); },
    onhello: () => { renderContacts(); refreshHeader(); flush(cid); },
    onctl: m => onLinkCtl(cid, m),
    onAuthFail: () => { toast('Identity check failed for ' + c.name + ': that peer does not hold the key you saved. Connection closed.', 'error'); dropLink(cid); }
  });
  link.xf = new Xfer(link, xferUi(cid));
  M.links.set(cid, link);
  link.dog = setTimeout(() => { if (M.links.get(cid) === link && (link.state !== 'connected' || (!link.authed && !findContact(cid)))) { dropLink(cid); kick(cid); } }, 15000);  // stuck: start over
  return link;
}
function dropLink(cid) {
  const l = M.links.get(cid);
  if (!l) return;
  Log.i('link:' + sid(cid), 'link dropped', { state: l.state, authed: l.authed });
  clearTimeout(l.dog);
  l.xf.abortAll('Connection closed');
  l.close(); M.links.delete(cid);
  renderContacts(); refreshHeader();
}
const ID_RE = /^[0-9a-f]{32}$/, MAX_PENDING = 20, MAX_STRANGER_LINKS = 4;
const isBlocked = id => (D.settings.blocked || []).includes(id);
const pendingCount = () => contactsOf().filter(c => c.pending).length;
/* Who may connect to us? People in our contacts. And also anyone who ADDED us but whom we did not add: they connect,
   prove their identity cryptographically, and appear as a "message request" that we can accept (just reply) or block. */
function onSignalFrom(from, d) {
  if (typeof from !== 'string') return;
  const known = !!findContact(from);
  let l = M.links.get(from);
  if (!known) {
    const why = !ID_RE.test(from) || from === M.acct.id ? 'bad id' : D.settings.requests === false ? 'message requests are switched off' : isBlocked(from) ? 'blocked'
      : pendingCount() >= MAX_PENDING ? 'too many pending requests' : (!l && Array.from(M.links.keys()).filter(id => !findContact(id)).length >= MAX_STRANGER_LINKS) ? 'too many unknown connections at once' : '';
    if (why) { Log.warn('sig', 'DROPPED ' + sigKind(d) + ' from unknown ' + sid(from) + ': ' + why); return; }
    if (!l && !d.poke && !(d.description && d.description.type === 'offer')) return;  // stray candidates: ignore
    Log.i('sig', 'unknown sender ' + sid(from) + ' (they added us, we have not added them): accepting as a message request after the identity check');
  }
  if (d.poke) {  // the other side is waiting for us (lower ID) to make the offer
    Log.i('link:' + sid(from), 'poke received', { weAreLower: M.acct.id < from, linkState: l ? l.state : 'none', known });
    if (M.acct.id < from && !(l && l.state === 'connected')) { dropLink(from); ensureLink(from, true, !known); }
    return;
  }
  if (!l && d.description && d.description.type === 'offer') l = ensureLink(from, false, !known);
  if (l) l.onSignal(d);
}

/* ---------- conversation ---------- */
const safeRoomUrl = t => {
  try { const u = new URL(t); if (u.origin === location.origin && /^\/r\/[A-Za-z0-9_-]{16,64}$/.test(u.pathname)) return u.origin + u.pathname; } catch (e) { /* not a url */ }
  return null;
};
function openRoom(url) { window.open(url + '#n=' + encodeURIComponent(M.acct ? M.acct.name : '') + (hostKeys[url] ? '&h=' + hostKeys[url] : ''), '_blank', 'noopener'); }
/* Outgoing: 'pending' = waiting locally (only on this device), 'server' = waiting on the server (end-to-end encrypted,
   RAM only), 'sent' = delivered. We keep both times: ts = when it was sent (written), dts = when delivery was confirmed.
   Incoming: sts = the sender's clock when sent, ts = when it arrived here. Each time comes from the clock of the device that recorded it. */
function msgMeta(m) {
  if (m.dir === 'in') return (m.sts ? 'sent ' + fmtDT(m.sts) + ' · ' : '') + 'received ' + fmtDT(m.ts) + (m.via === 'server' ? ' (via server)' : '');
  const where = m.st === 'sent' ? '✓ delivered' + (m.dts ? ' ' + fmtDT(m.dts) : '') : (m.st === 'server' || m.q) ? '☁ waiting on the server' : '⏳ waiting locally';
  return 'sent ' + fmtDT(m.ts) + ' · ' + where;
}
function markDelivered(cid, msg) {
  if (!msg || msg.st === 'sent') return;
  Log.i('msg', 'DELIVERED ' + sid(msg.id) + ' to ' + sid(cid), { tookMs: Date.now() - msg.ts, wasStatus: msg.st });
  msg.st = 'sent'; msg.dts = Date.now(); saveConv(convKey(M.acct.id, cid));
  refreshMsgEl(cid, msg); renderContacts();
}
function refreshMsgEl(cid, msg) {
  if (M.sel !== cid) return;
  const old = $('log').querySelector('[data-id="' + msg.id + '"]');
  if (old) old.replaceWith(msgEl(msg));
}
function msgEl(m) {
  const d = el('div', 'msg' + (m.dir === 'out' ? ' out' : '') + (m.dir === 'sys' ? ' sys' : ''));
  d.dataset.id = m.id;
  if (m.kind === 'invite') {
    d.append(el('div', null, m.dir === 'out' ? 'You started a meeting' : 'Meeting invitation'));
    const u = safeRoomUrl(m.text);
    if (u) { const b = el('button', 'small on', 'Join meeting'); b.onclick = () => openRoom(u); d.append(b); }
    else d.append(el('div', 'dim', 'Link ignored (not from this server)'));
  } else d.append(document.createTextNode(m.text));
  if (m.dir !== 'sys') d.append(el('div', 'meta', msgMeta(m)));
  return d;
}
function renderConv() {
  const log = $('log'), c = curContact();
  log.textContent = '';
  $('form').hidden = !c; $('btnCall').hidden = !c; $('btnInfo').hidden = !c;
  if (!c) {
    log.append(Object.assign(el('div', null, M.acct
      ? 'Select a contact, or add one with the Add button. You need their contact code. They do not need yours: once you add them they can answer you.'
      : 'Nothing here yet. Generate an account on the left (or drop an exported one), then add a contact by pasting their contact code.'), { id: 'empty' }));
    $('cname').textContent = M.acct ? M.acct.name : 'No chat selected'; $('cstat').textContent = '';
    return;
  }
  for (const m of getConv(M.acct.id, c.id).msgs) log.append(msgEl(m));
  log.scrollTop = log.scrollHeight;
  refreshHeader();
}
function refreshHeader() {
  const c = curContact();
  if (!c) return;
  $('cname').textContent = c.name;
  const l = M.links.get(c.id);
  let s = 'offline: messages are delivered when they come online';
  if (M.online.has(c.id)) s = l ? (l.authed && l.state === 'connected' ? 'online, direct encrypted connection (identity verified)' : l.state === 'connected' ? 'verifying identity...' : 'connecting (' + l.state + ')...' + (queueAllowed(c, true) ? ' messages go through the server meanwhile' : '')) : 'online';
  if (!M.ok) s = 'you are offline';
  $('cstat').textContent = s;
}
function renderContacts() {
  const box = $('contacts'); box.textContent = '';
  if (!M.acct) { box.append(el('div', 'dim', 'Select or generate an account first.')); return; }
  const list = contactsOf().slice().sort((a, b) => (b.last || 0) - (a.last || 0) || a.name.localeCompare(b.name));
  if (!list.length) box.append(el('div', 'dim', 'No contacts yet. Use Add and paste a contact code.'));
  for (const c of list) {
    const l = M.links.get(c.id), row = el('div', 'item' + (M.sel === c.id ? ' sel' : ''));
    const nm = el('div', 'nm'), msgs = getConv(M.acct.id, c.id).msgs, last = msgs[msgs.length - 1];
    nm.append(document.createTextNode(c.name), el('span', 'sub', last ? (last.kind === 'invite' ? 'Meeting invitation' : last.dir === 'sys' ? last.text : (last.dir === 'out' ? 'You: ' : '') + last.text) : (M.online.has(c.id) ? 'online' : 'offline')));
    row.append(el('span', 'dot ' + (l && l.state === 'connected' && l.authed ? 'connected' : M.online.has(c.id) ? 'online' : '')), nm);
    if (c.pending) row.append(el('span', 'badge', 'request'));
    if (c.unread) row.append(el('span', 'badge', String(c.unread)));
    row.onclick = () => selectContact(c.id);
    box.append(row);
  }
  updateBadge();
}
function selectContact(cid) {
  M.sel = cid;
  const c = curContact();
  if (c && c.unread) { c.unread = 0; saveContacts(M.acct.id); }
  if (M.online.has(cid)) kick(cid, true);
  renderContacts(); renderConv(); renderInfo(); setView('mid');
  $('msgIn').focus();
}
function pushMsg(cid, m) {
  const conv = getConv(M.acct.id, cid), c = findContact(cid);
  conv.msgs.push(m); c.last = m.ts;
  saveConv(convKey(M.acct.id, cid)); saveContacts(M.acct.id);
  if (M.sel === cid) { const log = $('log'); log.append(msgEl(m)); log.scrollTop = log.scrollHeight; }
  renderContacts();
}
/* Offline queue (only when the server was started with --queue N): the message is encrypted to the contact's key
   (ephemeral ECDH + AES-GCM) and signed by us, so the server only ever holds opaque ciphertext, in RAM, until delivery. */
const ECD = { name: 'ECDH', namedCurve: 'P-256' };
const qAad = (to, e, iv) => te.encode('pm-q1|' + to + '|' + e + '|' + iv);
async function queueSeal(c, m) {
  const eph = await crypto.subtle.generateKey(ECD, true, ['deriveBits']);
  const theirs = await crypto.subtle.importKey('raw', b64u.dec(c.pub), ECD, false, []);
  const bits = await crypto.subtle.deriveBits({ name: 'ECDH', public: theirs }, eph.privateKey, 256);
  const key = await crypto.subtle.importKey('raw', bits, 'AES-GCM', false, ['encrypt']);
  const e = b64u.enc(new Uint8Array(await crypto.subtle.exportKey('raw', eph.publicKey))), iv = rnd(12), ivs = b64u.enc(iv);
  const ct = b64u.enc(new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv, additionalData: qAad(c.id, e, ivs) }, key, te.encode(JSON.stringify({ id: m.id, text: m.text, kind: m.kind, ts: m.ts, name: M.acct.name })))));
  const sig = b64u.enc(new Uint8Array(await crypto.subtle.sign(ECS, M.signKey, te.encode('pm-q1|' + c.id + '|' + e + '|' + ivs + '|' + ct))));
  return JSON.stringify({ e, iv: ivs, ct, sig, pub: b64u.enc(M.pubRaw) });
}
async function queueOpen(from, blob) {  // -> message id once it is verified, decrypted and stored (or already known)
  let c = findContact(from);
  const o = JSON.parse(blob);
  let pubB64 = c ? c.pub : o.pub;
  if (!c) {  // from someone who added us but whom we have not added: the key must hash to the sender ID the server vouches for
    if (typeof pubB64 !== 'string' || D.settings.requests === false || isBlocked(from)) return null;
    if ((await checkPub(pubB64)).id !== from) return null;
  }
  const sk = await crypto.subtle.importKey('raw', b64u.dec(pubB64), ECP, false, ['verify']);
  if (!(await crypto.subtle.verify(ECS, sk, b64u.dec(o.sig), te.encode('pm-q1|' + M.acct.id + '|' + o.e + '|' + o.iv + '|' + o.ct)))) return null;
  const { kty, crv, x, y, d } = M.acct.priv;
  const mine = await crypto.subtle.importKey('jwk', { kty, crv, x, y, d, ext: true }, ECD, false, ['deriveBits']);
  const eph = await crypto.subtle.importKey('raw', b64u.dec(o.e), ECD, false, []);
  const key = await crypto.subtle.importKey('raw', await crypto.subtle.deriveBits({ name: 'ECDH', public: eph }, mine, 256), 'AES-GCM', false, ['decrypt']);
  const p = JSON.parse(td.decode(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: b64u.dec(o.iv), additionalData: qAad(M.acct.id, o.e, o.iv) }, key, b64u.dec(o.ct))));
  if (typeof p.id !== 'string' || typeof p.text !== 'string') return null;
  if (!c) { c = await adoptStranger(from, pubB64, p.name); if (!c) return null; }
  const id = p.id.slice(0, 32);
  if (getConv(M.acct.id, from).msgs.some(x => x.id === id)) return id;
  const msg = { id, ts: Date.now(), sts: +p.ts || 0, dir: 'in', text: p.text.slice(0, 4000), st: 'recv', kind: p.kind === 'invite' ? 'invite' : 'text', via: 'server' };
  if (!(M.sel === from && document.visibilityState === 'visible')) c.unread = (c.unread || 0) + 1;
  pushMsg(from, msg);
  if (msg.kind === 'invite') incomingCall(c, msg, false); else notify(c, msg);
  return id;
}
/* Is the server queue used for this contact? Per contact override ('direct' / 'server'), else the global setting. */
function queueAllowed(c, relay) {  // relay = the contact is online: handing it over costs the server no storage, so it needs no --queue
  if (!M.ok || (!relay && !ICE.queue)) return false;
  return c.queue === 'direct' ? false : c.queue === 'server' ? true : D.settings.queue !== false;
}
const qwait = new Map(), pumping = new Set();
/* Hand waiting-locally messages to the server queue, oldest first, one pair at a time. The server keeps the EARLIEST
   messages of each pair; once its queue for this contact is full it refuses the rest, which then simply stay here. */
async function pumpQueue(cid) {
  const c = findContact(cid), a = M.acct;
  const relay = M.online.has(cid);
  if (!c || !a || pumping.has(cid) || directUp(cid) || !queueAllowed(c, relay)) return;
  pumping.add(cid);
  try {
    for (const m of getConv(a.id, cid).msgs) {
      if (m.dir !== 'out' || m.st !== 'pending' || m.q) continue;
      if (M.acct !== a || !M.ok || directUp(cid) || !findContact(cid) || !queueAllowed(c, M.online.has(cid))) break;
      Log.i('queue', (relay ? 'RELAY via server (contact is online but the direct channel is not up: ' + directWhy(cid) + ')' : 'queueing on server (contact offline)') + ' ' + sid(m.id));
      let blob;
      try { blob = await queueSeal(c, m); } catch (e) { break; }
      if (blob.length > 12000) { Log.warn('queue', 'too large for the server queue; stays waiting locally', { id: sid(m.id) }); break; }  // keeps order
      const r = await new Promise(res => {
        const t = setTimeout(() => { qwait.delete(m.id); res('timeout'); }, 6000);
        qwait.set(m.id, v => { clearTimeout(t); qwait.delete(m.id); res(v); });
        wsSend({ type: 'queue', to: cid, mid: m.id, blob });
      });
      Log.i('queue', 'server answered ' + r + ' for ' + sid(m.id));
      if (r === 'ok' && relay) M.relayHint[cid] = Date.now();  // remember: direct does not work with this contact, skip the wait next time
      if (r !== 'ok') break;  // full / offline: this and all later messages stay waiting locally
      m.st = 'server'; saveConv(convKey(a.id, cid)); refreshMsgEl(cid, m);
    }
  } finally { pumping.delete(cid); renderContacts(); }
}
function sendText(text, kind) {
  const c = curContact();
  if (!c) return;
  if (c.pending) { delete c.pending; saveContacts(M.acct.id); renderContacts(); renderInfo(); Log.i('contacts', 'request from ' + sid(c.id) + ' accepted by replying'); }
  const m = { id: hex(rnd(8)), ts: Date.now(), dir: 'out', text, st: 'pending', kind: kind || 'text' };
  pushMsg(c.id, m);
  Log.i('msg', 'NEW ' + (m.kind) + ' ' + sid(m.id) + ' to ' + sid(c.id), { chars: text.length, contactOnline: M.online.has(c.id), direct: directWhy(c.id), serverFallback: queueAllowed(c, M.online.has(c.id)) });
  if (M.online.has(c.id)) { kick(c.id, true); if (!directUp(c.id) && M.relayHint[c.id] && Date.now() - M.relayHint[c.id] < 600000) { Log.i('msg', 'direct path was down recently: relaying at once'); pumpQueue(c.id); } }
  else { wsSend({ type: 'wake', to: c.id }); pumpQueue(c.id); }
  flush(c.id);
}
/* Is the direct, identity-checked channel to this contact ready to carry messages? */
function directUp(cid) { const l = M.links.get(cid); return !!(l && l.authed && l.helloSent && l.ctl.readyState === 'open'); }
function directWhy(cid) {  // why not, in words (for the log and the status line)
  const l = M.links.get(cid);
  if (!l) return M.online.has(cid) ? 'no connection started yet' : 'contact offline';
  if (l.ctl.readyState !== 'open') return 'control channel ' + l.ctl.readyState + ' (pc ' + l.pc.connectionState + ', ice ' + l.pc.iceConnectionState + ')';
  if (!l.helloSent) return 'our hello not sent yet';
  if (!l.authed) return 'waiting for their hello / identity check';
  return 'ready';
}
function flush(cid) {
  const todo = getConv(M.acct.id, cid).msgs.filter(m => m.dir === 'out' && m.st !== 'sent');
  if (!todo.length) return;
  if (!directUp(cid)) { Log.d('msg', 'flush to ' + sid(cid) + ': ' + todo.length + ' waiting, direct channel not ready: ' + directWhy(cid)); return; }
  const l = M.links.get(cid);
  for (const m of todo) { const ok = l.sendCtl({ t: 'msg', id: m.id, text: m.text, kind: m.kind, ts: m.ts }); Log.i('msg', 'sent over direct channel to ' + sid(cid), { id: sid(m.id), ok, status: m.st }); }
}
/* A message is stuck if it has waited a long time although the contact is online: dump everything useful. */
function stuckCheck() {
  if (!M.acct) return;
  const now = Date.now();
  for (const c of contactsOf()) {
    if (!M.online.has(c.id)) continue;
    for (const m of getConv(M.acct.id, c.id).msgs) {
      if (m.dir !== 'out' || m.st === 'sent' || m.stuckLogged || now - m.ts < 8000) continue;
      m.stuckLogged = true;
      const l = M.links.get(c.id);
      if (m.st === 'server') Log.warn('stuck', 'message ' + sid(m.id) + ' is on the server, the recipient ' + sid(c.id) + ' is ONLINE but has not confirmed it after ' + Math.round((now - m.ts) / 1000) + 's: their page may be an OLD build (check build numbers), or they blocked you / switched requests off');
      Log.warn('stuck', 'message ' + sid(m.id) + ' to ONLINE contact ' + sid(c.id) + ' still not delivered after ' + Math.round((now - m.ts) / 1000) + 's', {
        status: m.st, why: directWhy(c.id), serverQueue: ICE.queue, relayAllowed: queueAllowed(c, true), link: l ? { state: l.state, pc: l.pc.connectionState, ice: l.pc.iceConnectionState, gather: l.pc.iceGatheringState, signaling: l.pc.signalingState, ctl: l.ctl.readyState, authed: l.authed, helloSent: !!l.helloSent, restarts: l.restarts, ageMs: now - l.t0 } : null });
    }
  }
}
function onLinkCtl(cid, m) {
  const c = findContact(cid), l = M.links.get(cid);
  if (!c || !l) return;
  if (m.t === 'msg' && typeof m.id === 'string' && typeof m.text === 'string') {
    Log.i('msg', 'RECEIVED over direct channel from ' + sid(cid), { id: sid(m.id), kind: m.kind, chars: m.text.length });
    Log.d('msg', 'sending ack to ' + sid(cid), { id: sid(m.id) });
    l.sendCtl({ t: 'ack', id: m.id });
    const conv = getConv(M.acct.id, cid);
    if (conv.msgs.some(x => x.id === m.id.slice(0, 32))) { Log.d('msg', 'duplicate ignored (already have it)', { id: sid(m.id) }); return; }
    const msg = { id: m.id.slice(0, 32), ts: Date.now(), sts: +m.ts || 0, dir: 'in', text: m.text.slice(0, 4000), st: 'recv', kind: m.kind === 'invite' ? 'invite' : 'text' };
    const seen = M.sel === cid && document.visibilityState === 'visible';
    if (!seen) { c.unread = (c.unread || 0) + 1; }
    pushMsg(cid, msg);
    if (msg.kind === 'invite') incomingCall(c, msg, true); else notify(c, msg);
  } else if (m.t === 'ack' && typeof m.id === 'string') {
    Log.i('msg', 'ACK received from ' + sid(cid), { id: sid(m.id) });
    markDelivered(cid, getConv(M.acct.id, cid).msgs.find(x => x.id === m.id && x.dir === 'out'));
  }
}
/* ---------- incoming meeting: notification + loud ring ---------- */
const Ring = {
  ctx: null, timer: null, stop_: null, flash: null,
  unlock() {
    try {
      if (!this.ctx) this.ctx = new (window.AudioContext || window.webkitAudioContext)();
      if (this.ctx.state === 'suspended') this.ctx.resume();
    } catch (e) { /* no audio */ }
  },
  burst() {  // a classic double-ring, two square-wave tones, as loud as the volume setting allows
    const x = this.ctx;
    if (!x || x.state !== 'running') return false;
    const v = Math.max(0, Math.min(1, (+D.settings.ringVol || 0) / 100)) * 0.45, t0 = x.currentTime;
    for (const off of [0, 0.55]) for (const f of [880, 1109]) {
      const o = x.createOscillator(), g = x.createGain();
      o.type = 'square'; o.frequency.value = f;
      g.gain.setValueAtTime(0, t0 + off); g.gain.linearRampToValueAtTime(v, t0 + off + 0.02);
      g.gain.setValueAtTime(v, t0 + off + 0.4); g.gain.linearRampToValueAtTime(0, t0 + off + 0.45);
      o.connect(g); g.connect(x.destination); o.start(t0 + off); o.stop(t0 + off + 0.5);
    }
    return true;
  },
  start(seconds) {
    this.stop();
    if (D.settings.ring === false) return;
    this.unlock();
    const go = () => { this.burst(); try { navigator.vibrate && navigator.vibrate([400, 200, 400]); } catch (e) { /* ignore */ } };
    go(); this.timer = setInterval(go, 2600);
    const base = document.title; let on = false;
    this.flash = setInterval(() => { on = !on; document.title = on ? '📞 Incoming meeting' : base; }, 800);
    this.base = base;
    this.stop_ = setTimeout(() => this.stop(), (seconds || 45) * 1000);
  },
  blip() {  // a very short, soft two-note chime
    this.unlock();
    const x = this.ctx;
    if (!x || x.state !== 'running') return;
    const t0 = x.currentTime;
    [[988, 0], [1319, 0.09]].forEach(([f, off]) => {
      const o = x.createOscillator(), g = x.createGain();
      o.type = 'sine'; o.frequency.value = f;
      g.gain.setValueAtTime(0, t0 + off); g.gain.linearRampToValueAtTime(0.18, t0 + off + 0.01); g.gain.exponentialRampToValueAtTime(0.001, t0 + off + 0.13);
      o.connect(g); g.connect(x.destination); o.start(t0 + off); o.stop(t0 + off + 0.15);
    });
  },
  stop() {
    clearInterval(this.timer); clearInterval(this.flash); clearTimeout(this.stop_);
    this.timer = this.flash = this.stop_ = null;
    if (this.base) { this.base = null; lastBadge = -1; updateBadge(); }
    try { navigator.vibrate && navigator.vibrate(0); } catch (e) { /* ignore */ }
  }
};
for (const ev of ['pointerdown', 'keydown', 'touchstart']) window.addEventListener(ev, () => Ring.unlock(), { passive: true, capture: true });
let callClose = null;
/* `live` = the invitation arrived over the direct connection, i.e. the caller is online and waiting right now.
   One that sat in the server queue only gets a notification (and a ring only if it is still fresh). */
function incomingCall(c, msg, live) {
  const url = safeRoomUrl(msg.text);
  if (!url) { notify(c, msg); return; }
  const fresh = live || (msg.sts && Math.abs(Date.now() - msg.sts) < 60000);
  if (!fresh) { notify(c, msg); return; }
  if (callClose) callClose();
  if (D.settings.notify !== false && 'Notification' in window && Notification.permission === 'granted') {
    const opts = { body: 'Started a meeting. Open Private Messenger to join.', tag: 'pm-call-' + c.id, icon: '/icon-192.png', badge: '/icon-192.png', renotify: true, requireInteraction: true, vibrate: [400, 200, 400], data: { cid: c.id } };
    const fb = () => { try { const n = new Notification(c.name + ' started a meeting', opts); n.onclick = () => { window.focus(); n.close(); }; } catch (e) { /* not allowed */ } };
    if ('serviceWorker' in navigator) navigator.serviceWorker.ready.then(r => r.showNotification(c.name + ' started a meeting', opts)).catch(fb); else fb();
  }
  Ring.start(45);
  callClose = modal(c.name + ' started a meeting', (body, close) => {
    body.append(el('p', null, c.name + ' is waiting for you in a meeting room.'));
    const acts = el('div', 'acts'), jn = el('button', 'on', 'Join meeting'), no = el('button', null, 'Dismiss');
    jn.onclick = () => { close(); openRoom(url); };
    no.onclick = () => close();
    acts.append(jn, no); body.append(acts);
  }, () => { Ring.stop(); callClose = null; });
  selectContact(c.id);
}
/* Web Push: lets the server wake a CLOSED app (it sends a content-free nudge, we show a generic notification).
   Android and desktop browsers work from the browser; iOS (16.4+) only for the app added to the Home Screen. */
const SWI = { ok: false, err: '', scope: '' };   // service worker status (needs HTTPS the browser trusts)
async function pushStatus() {
  if (!('serviceWorker' in navigator)) return 'No: this browser has no service workers.';
  if (!window.isSecureContext) return 'No: the page is not a secure context (HTTPS needed).';
  if (SWI.err) return 'No: the service worker could not be registered (' + SWI.err + '). Browsers refuse service workers on a self-signed or untrusted HTTPS certificate: use a real certificate (e.g. Let\'s Encrypt on a domain name, or a reverse proxy) for push, closed-app notifications and a proper app install.';
  if (!('PushManager' in window)) return 'No: this browser has no Push API (on iPhone/iPad: add the app to the Home Screen first, iOS 16.4+).';
  if (!('Notification' in window) || Notification.permission !== 'granted') return 'No: notification permission is ' + (window.Notification ? Notification.permission : 'unavailable') + '.';
  if (!ICE.vapid) return 'No: this server has push switched off.';
  try { const reg = await navigator.serviceWorker.ready, sub = await reg.pushManager.getSubscription(); return sub ? 'Yes: this device is subscribed (' + new URL(sub.endpoint).host + '). Use "Send a test push" to confirm.' : 'Not yet: no push subscription. It is created when you are online with permission granted.'; } catch (e) { return 'Unknown: ' + (e && e.message || e); }
}
async function pushSetup() {
  if (!M.ok || !ICE.vapid || D.settings.push === false || !('serviceWorker' in navigator) || !('PushManager' in window) || !('Notification' in window) || Notification.permission !== 'granted') return;
  try {
    const reg = await navigator.serviceWorker.ready, key = b64u.dec(ICE.vapid);
    let sub = await reg.pushManager.getSubscription();
    const cur = sub && sub.options && sub.options.applicationServerKey ? new Uint8Array(sub.options.applicationServerKey) : null;
    if (sub && cur && (cur.length !== key.length || cur.some((v, i) => v !== key[i]))) { await sub.unsubscribe(); sub = null; }
    if (!sub) sub = await reg.pushManager.subscribe({ userVisibleOnly: true, applicationServerKey: key });
    wsSend({ type: 'push-sub', endpoint: sub.endpoint });
    Log.i('push', 'subscribed for wake-ups', { service: new URL(sub.endpoint).host });
  } catch (e) { Log.err('push', 'could not subscribe: ' + (e && e.name) + ': ' + (e && e.message) + (e && e.name === 'AbortError' ? ' (the push service is unreachable or blocked, common in privacy browsers and without Google services)' : '')); }
}
async function pushOff() {
  try { wsSend({ type: 'push-unsub' }); const reg = await navigator.serviceWorker.ready, sub = await reg.pushManager.getSubscription(); if (sub) await sub.unsubscribe(); } catch (e) { /* ignore */ }
}
function notify(c, msg) {
  if (D.settings.sound !== false) Ring.blip();
  if (!D.settings.notify || !('Notification' in window) || Notification.permission !== 'granted') return;
  if (document.visibilityState === 'visible' && M.sel === c.id) return;
  const body = D.settings.preview ? (msg.kind === 'invite' ? 'Meeting invitation' : msg.text.slice(0, 120)) : 'New message';
  const opts = { body, tag: 'pm-' + c.id, icon: '/icon-192.png', badge: '/icon-192.png', renotify: true, data: { cid: c.id } };
  const fallback = () => { try { const n = new Notification(c.name, opts); n.onclick = () => { window.focus(); selectContact(c.id); n.close(); }; } catch (e) { /* not allowed here */ } };
  if ('serviceWorker' in navigator) navigator.serviceWorker.ready.then(r => r.showNotification(c.name, opts)).catch(fallback); else fallback();
}
document.addEventListener('visibilitychange', () => {
  const c = curContact();
  if (document.visibilityState === 'visible' && c && c.unread) { c.unread = 0; saveContacts(M.acct.id); renderContacts(); }
});
function xferUi(cid) {
  const mk = xferRowIn($('xfers'));
  const sys = text => { if (M.acct) pushMsg(cid, { id: hex(rnd(8)), ts: Date.now(), dir: 'sys', text, kind: 'sys' }); };
  return {
    row: mk,
    event: (kind, info) => {
      const c = findContact(cid);
      if (kind === 'incoming') { toast((c ? c.name : 'Someone') + ' wants to send you ' + info.name); if (c && M.sel !== cid) { c.unread = (c.unread || 0) + 1; renderContacts(); } }
      else if (kind === 'received') sys('Received file ' + info.name + ' (' + fmtBytes(info.size) + ')');
      else if (kind === 'sent') sys('Sent file ' + info.name + ' (' + fmtBytes(info.size) + ')');
    }
  };
}
function sendFiles(files) {
  const c = curContact();
  if (!c) { toast('Select a contact first.', 'warn'); return; }
  const l = M.online.has(c.id) ? ensureLink(c.id, true) : null;
  if (!l || !l.xf.ready()) { toast(c.name + ' is not connected right now. Files are only sent directly, when both are online.', 'warn'); return; }
  for (const f of files) l.xf.offer(f);
}
$('form').onsubmit = e => {
  e.preventDefault();
  const t = $('msgIn').value.trim();
  if (!t) return;
  sendText(t); $('msgIn').value = '';
};
$('btnAttach').onclick = () => $('fileIn').click();
$('fileIn').onchange = e => { sendFiles(Array.from(e.target.files)); e.target.value = ''; };
$('btnBack').onclick = $('btnBack2').onclick = () => setView('left');
$('btnInfo').onclick = () => setView('right');
$('btnCall').onclick = async () => {
  const c = curContact();
  if (!c) return;
  try {
    const url = await createRoom();
    sendText(url, 'invite');
    openRoom(url);
    if (!M.online.has(c.id)) toast(c.name + ' is offline; the invitation is delivered when they come online (the room lasts 10 minutes without anyone in it).', 'warn');
  } catch (e) { toast('Could not create a meeting: ' + e.message, 'error'); }
};
$('btnMeet').onclick = async () => {
  try {
    const url = await createRoom();
    modal('Meeting room ready', (body, close) => {
      body.append(el('p', 'dim', 'Send this link to anyone. Guests join from their browser without an account. The room disappears when everyone has left.'));
      const t = el('textarea'); t.value = url; t.readOnly = true; body.append(t);
      const acts = el('div', 'acts'), cp = el('button', null, 'Copy link'), jn = el('button', 'on', 'Join now');
      cp.onclick = () => copyText(url, 'Link copied'); jn.onclick = () => { close(); openRoom(url); };
      acts.append(cp, jn); body.append(acts);
    });
  } catch (e) { toast('Could not create a meeting: ' + e.message, 'error'); }
};

/* ---------- contacts ---------- */
async function adoptStranger(id, pubB64, name) {  // -> the new pending contact, or null if refused
  const have = findContact(id);
  if (have) return have;
  if (!M.acct || D.settings.requests === false || isBlocked(id) || pendingCount() >= MAX_PENDING) return null;
  let k;
  try { k = await checkPub(pubB64); } catch (e) { return null; }
  if (k.id !== id || id === M.acct.id) return null;
  if (findContact(id)) return findContact(id);  // added by hand while we were checking the key
  const c = { id, name: String(name || '').trim().slice(0, 40) || 'contact-' + id.slice(0, 4), pub: b64u.enc(k.raw), added: Date.now(), unread: 0, last: 0, pending: true };
  D.contacts.get(M.acct.id).push(c); saveContacts(M.acct.id); sendWatch(); renderContacts();
  Log.i('contacts', 'new message request from ' + sid(id));
  pushMsg(id, { id: hex(rnd(8)), ts: Date.now(), dir: 'sys', text: c.name + ' added you and is writing to you. This is a message request: reply to accept, or open the details panel to block.', st: 'recv', kind: 'sys' });
  toast('Message request from ' + c.name, 'warn');
  return c;
}
/* A scanned link (https://this-server/#add=CODE) or a scanned QR arrives here: show who it is and ask before adding. */
let ADD_PENDING = null;
async function promptAdd(code) {
  if (!M.acct) { ADD_PENDING = code; toast('Unlock and select an account first: then you will be asked to add the contact.', 'warn'); return; }
  let p, k;
  try { p = parseCode(code); k = await checkPub(p.pub); } catch (e) { toast('That is not a Private Messenger contact code.', 'error'); return; }
  if (k.id === M.acct.id) { toast('That is your own contact code.', 'warn'); return; }
  const have = findContact(k.id);
  if (have && !have.pending) { toast(have.name + ' is already in your contacts.'); selectContact(have.id); return; }
  const nm = p.name || 'this contact';
  if (!(await confirmBox('Add ' + nm + '?', 'ID ' + groups(k.id.slice(0, 12)) + '... Compare it with what they see in their own app if you want to be sure. Add them to the contacts of ' + M.acct.name + '?', 'Add'))) return;
  try { const c = await addContact(code); toast('Added ' + c.name); selectContact(c.id); } catch (e) { toast('Could not add: ' + (e.message || e), 'error'); }
}
const codeFrom = raw => { const m = /[#&]add=([^&\s]+)/.exec(String(raw)); if (m) { try { return decodeURIComponent(m[1]); } catch (e) { return null; } } return String(raw).trim().startsWith('pm1.') ? String(raw).trim() : null; };
const addChan = 'BroadcastChannel' in window ? new BroadcastChannel('pm-add') : null;
if (addChan) addChan.onmessage = e => { const c = e.data && typeof e.data.add === 'string' ? e.data.add.slice(0, 700) : null; if (c) { if ($('msgr').hidden) ADD_PENDING = c; else { promptAdd(c); window.focus(); } } };
async function scanQr() {
  if (!M.acct) { toast('Select an account first.', 'warn'); return; }
  let det, stream;
  try { det = new BarcodeDetector({ formats: ['qr_code'] }); } catch (e) { toast('This browser cannot scan QR codes. Use the phone camera app: the code opens this app.', 'warn'); return; }
  try { stream = await navigator.mediaDevices.getUserMedia({ video: { facingMode: 'environment' } }); } catch (e) { mediaError('camera', e); return; }
  let timer = null, done = false;
  modal('Scan a contact QR code', body => {
    const v = el('video'); v.muted = true; v.playsInline = true; v.srcObject = stream; v.style.width = '100%'; v.style.borderRadius = '8px'; body.append(v, el('p', 'dim', 'Point the camera at the QR code in the other person\'s "My contact code" window.'));
    v.play().catch(() => {});
    timer = setInterval(async () => {
      if (done || v.readyState < 2) return;
      try { const r = await det.detect(v); const c = r.length ? codeFrom(r[0].rawValue) : null; if (c) { done = true; clearInterval(timer); stream.getTracks().forEach(t => t.stop()); document.querySelectorAll('.ov').forEach(o => o.remove()); promptAdd(c); } } catch (e) { /* keep trying */ }
    }, 300);
  }, () => { clearInterval(timer); stream.getTracks().forEach(t => t.stop()); });
}
$('btnScan').onclick = scanQr;
if ('BarcodeDetector' in window && navigator.mediaDevices) $('btnScan').hidden = false;
async function addContact(codeText) {
  if (!M.acct) throw new Error('Select an account first');
  const p = parseCode(codeText), k = await checkPub(p.pub);
  if (k.id === M.acct.id) throw new Error('That is your own contact code');
  const have = findContact(k.id);
  if (have && have.pending) { delete have.pending; saveContacts(M.acct.id); renderContacts(); renderInfo(); return have; }  // adding someone who already wrote to us accepts the request
  if (have) throw new Error('Already in your contacts');
  D.settings.blocked = (D.settings.blocked || []).filter(x => x !== k.id);
  const c = { id: k.id, name: (p.name || 'contact-' + k.id.slice(0, 4)).trim().slice(0, 40), pub: b64u.enc(k.raw), added: Date.now(), unread: 0, last: 0 };
  D.contacts.get(M.acct.id).push(c); saveContacts(M.acct.id);
  sendWatch(); renderContacts();
  return c;
}
$('btnAddC').onclick = async () => {
  if (!M.acct) { toast('Generate or import an account first.', 'warn'); return; }
  const r = await ask('Add contact', [{ key: 'code', type: 'textarea', label: 'Their contact code', ph: 'pm1.xxxxxxxx...', check: v => v.trim() ? '' : 'Paste a code' }], 'Add',
    'Ask them to open "My contact code" (or the ... menu of their account) and send it to you over a channel you trust. Adding them is enough for a conversation: they see you as a message request and can reply.');
  if (!r) return;
  try { const c = await addContact(r.code); toast('Added ' + c.name); selectContact(c.id); } catch (e) { toast('Could not add: ' + (e.message || e), 'error'); }
};
/* QR code of a link that opens this app and offers to add the contact: any phone camera can scan it, and the in-app scanner reads it too. */
const shareLink = code => location.origin + '/#add=' + encodeURIComponent(code);
function qrSvg(text, px) {
  const q = QR(0, 'M'); q.addData(text); q.make();
  const n = q.getModuleCount(), m = 4, ns = 'http://www.w3.org/2000/svg', svg = document.createElementNS(ns, 'svg');
  svg.setAttribute('viewBox', '0 0 ' + (n + 2 * m) + ' ' + (n + 2 * m)); svg.setAttribute('width', px); svg.setAttribute('height', px);
  svg.setAttribute('shape-rendering', 'crispEdges'); svg.setAttribute('role', 'img'); svg.setAttribute('aria-label', 'QR code');
  const bg = document.createElementNS(ns, 'rect'); bg.setAttribute('width', n + 2 * m); bg.setAttribute('height', n + 2 * m); bg.setAttribute('fill', '#ffffff'); svg.append(bg);
  let d = '';
  for (let r = 0; r < n; r++) for (let c = 0; c < n; c++) if (q.isDark(r, c)) d += 'M' + (c + m) + ' ' + (r + m) + 'h1v1h-1z';
  const path = document.createElementNS(ns, 'path'); path.setAttribute('d', d); path.setAttribute('fill', '#000000'); svg.append(path);
  return svg;
}
$('btnCode').onclick = () => {
  if (!M.acct) { toast('Generate or import an account first.', 'warn'); return; }
  const a = M.acct, code = makeCode(a);
  modal('Contact code for ' + a.name, body => {
    body.append(el('p', 'dim', 'This is your public identity. Anyone who has it can add you, so share it only with people you want to hear from. One side adding the other is enough to start a conversation.'));
    try {
      const box = el('div', 'qrbox'); box.append(qrSvg(shareLink(code), 240));
      body.append(box, el('p', 'dim', 'Scan with a phone camera: it opens this app and asks whether to add ' + a.name + '. Or use "Scan" in the contacts list of the other app.'));
    } catch (e) { Log.warn('qr', 'could not draw the QR code', { err: String(e && e.message || e) }); }
    const t = el('textarea'); t.value = code; t.readOnly = true; body.append(t);
    const acts = el('div', 'acts'), cp = el('button', 'on', 'Copy'), dl = el('button', null, 'Download card');
    cp.onclick = () => copyText(code, 'Contact code copied');
    dl.onclick = () => download('contact-' + a.name.replace(/\W+/g, '_') + '.json', JSON.stringify({ kind: 'pm-contact', v: 1, name: a.name, pub: a.pub }));
    acts.append(cp, dl); body.append(acts);
  });
};
function renderInfo() {
  const box = $('info'), c = curContact();
  box.textContent = '';
  if (M.acct) {
    const me = icard('You: ' + M.acct.name);
    renderKV(me.kv, [['Account ID', groups(M.acct.id), 'Your identity on the network: a fingerprint of your public key. Contacts see this, the server sees it only while you are online.'], ...deviceRows(deviceInfo())]);
    me.root.append(el('p', 'dim', 'This is what any contact or website you connect to can read about this browser.'));
    box.append(me.root);
  }
  if (!c) return;
  const card = icard('Contact: ' + c.name), kv = card.kv;
  const rows = [['Name', c.name, null], ['Contact ID', groups(c.id), 'Fingerprint of their public key. Compare it with them over a phone call to be sure the code you added was not swapped.'],
    ['Added', new Date(c.added).toLocaleString(), null]];
  renderKV(kv, rows);
  const acts = el('div', 'acts');
  const b1 = el('button', 'small', 'Rename'), b2 = el('button', 'small', 'Clear history'), b3 = el('button', 'small danger', 'Remove contact');
  b1.onclick = async () => { const r = await ask('Rename contact', [{ key: 'n', label: 'Name', value: c.name, check: v => v.trim() ? '' : 'Enter a name' }]); if (r) { c.name = r.n.trim().slice(0, 40); saveContacts(M.acct.id); renderContacts(); renderConv(); renderInfo(); } };
  b2.onclick = async () => { if (await confirmBox('Clear history?', 'Deletes the saved messages with ' + c.name + ' from this browser only.', 'Clear')) { getConv(M.acct.id, c.id).msgs = []; saveConv(convKey(M.acct.id, c.id)); renderConv(); renderContacts(); } };
  b3.onclick = async () => {
    if (!(await confirmBox('Remove contact?', c.name + ' and the chat history are deleted from this browser.', 'Remove'))) return;
    dropLink(c.id); D.convs.delete(convKey(M.acct.id, c.id)); await Vault.remove('conv:' + convKey(M.acct.id, c.id));
    D.contacts.set(M.acct.id, contactsOf().filter(x => x !== c)); saveContacts(M.acct.id);
    M.sel = null; sendWatch(); renderContacts(); renderConv(); renderInfo(); setView('left');
  };
  acts.append(b1, b2, b3); card.root.append(acts);
  if (c.pending) {
    const ra = el('div', 'acts'), ok = el('button', 'small on', 'Accept'), bl = el('button', 'small danger', 'Block');
    ok.onclick = () => { delete c.pending; saveContacts(M.acct.id); renderContacts(); renderInfo(); toast('Accepted ' + c.name); };
    bl.onclick = async () => {
      if (!(await confirmBox('Block ' + c.name + '?', 'They are removed together with this chat, and their connection attempts are ignored from now on. You can clear the block list in Settings.', 'Block'))) return;
      D.settings.blocked = [...(D.settings.blocked || []), c.id]; saveSettings();
      dropLink(c.id); D.convs.delete(convKey(M.acct.id, c.id)); await Vault.remove('conv:' + convKey(M.acct.id, c.id));
      D.contacts.set(M.acct.id, contactsOf().filter(x => x !== c)); saveContacts(M.acct.id);
      M.sel = null; sendWatch(); renderContacts(); renderConv(); renderInfo(); setView('left');
    };
    ra.append(ok, bl); card.root.append(el('p', 'help', c.name + ' added you, you have not added them. Their identity is verified (the key behind their ID), but you know them only by the name they chose. Reply or Accept to make them a contact.'), ra);
  }
  const dsel = el('select');
  for (const [v, t] of [['', 'Use my default'], ['server', 'Server queue if offline'], ['direct', 'Direct only (never via server)']]) { const o = el('option', null, t); o.value = v; dsel.append(o); }
  dsel.value = c.queue || '';
  dsel.onchange = () => { if (dsel.value) c.queue = dsel.value; else delete c.queue; saveContacts(M.acct.id); pumpQueue(c.id); };
  card.root.append(el('label', null, 'Offline delivery for this contact'), dsel, el('p', 'help', ICE.queue > 0 ? 'Direct only keeps every message on this device until ' + c.name + ' is online.' : 'This server has no offline queue.'));
  box.append(card.root);
  const conn = icard('Connection with ' + c.name); conn.root.dataset.live = '1'; box.append(conn.root);
  const cp = el('button', 'small', 'Copy telemetry');
  cp.onclick = () => {
    const me = [['Account ID', M.acct.id, null], ...deviceRows(deviceInfo()).map(r => [r[0], r[1], null])];
    copyText(rowsToText('Private Messenger telemetry ' + fmtDT(Date.now()), []) + rowsToText('You', me) + rowsToText('Connection with ' + c.name, (M.lastRows || [['Not connected', 'no direct connection', null]]).map(r => [r[0], r[1], null])), 'Telemetry copied to the clipboard');
  };
  conn.root.append(cp);
  conn.kv.id = 'connKV'; refreshInfo();
}
async function refreshInfo() {
  const c = curContact(), kv = $('connKV');
  if (!c || !kv || M.infoBusy || $('msgr').hidden) return;
  M.infoBusy = true;
  try {
    const l = M.links.get(c.id);
    if (!l) { renderKV(kv, [['Not connected', 'No direct connection right now. ' + (M.online.has(c.id) ? 'Connecting...' : c.name + ' is offline, so nothing is exchanged with anyone.'), null]]); return; }
    const T = await readLink(l), rows = linkRows(l, T);
    rows.push(['Their device', null]);
    rows.push(...deviceRows(l.device));
    renderKV(kv, rows); M.lastRows = rows;
  } catch (e) { /* link closed meanwhile */ } finally { M.infoBusy = false; }
}

/* ---------- backups and imports ---------- */
async function exportAccount(a) {
  const r = await ask('Export account', [{ key: 'pass', type: 'password', label: 'File passphrase (optional)', help: 'The file contains your PRIVATE KEY. Set a passphrase to encrypt it. Leaving it empty creates an unprotected file: whoever has it can act as you.' }], 'Download');
  if (!r) return;
  const payload = { account: a }, f = { kind: 'pm-account', v: 1, enc: !!r.pass };
  if (r.pass) Object.assign(f, await encryptFile(payload, r.pass)); else f.data = payload;
  download('account-' + a.name.replace(/\W+/g, '_') + '.json', JSON.stringify(f));
}
async function exportAll() {
  const r = await ask('Export everything', [{ key: 'pass', type: 'password', label: 'Backup passphrase (optional)', help: 'Includes private keys, contacts, message history and settings (not transferred files). Without a passphrase the file is readable by anyone who obtains it.' }], 'Download');
  if (!r) return;
  await Vault.flushAll();
  const payload = { accounts: D.accounts, settings: D.settings, contacts: Object.fromEntries(D.contacts), convs: Object.fromEntries(D.convs) };
  const f = { kind: 'pm-backup', v: 1, created: Date.now(), enc: !!r.pass };
  if (r.pass) Object.assign(f, await encryptFile(payload, r.pass)); else f.data = payload;
  download('messenger-backup-' + new Date().toISOString().slice(0, 10) + '.json', JSON.stringify(f));
}
async function mergePayload(p) {
  let na = 0, nc = 0, nm = 0;
  const accounts = [].concat(p.account || [], p.accounts || []);
  for (const raw of accounts) {
    const a = await checkAccount(raw);
    if (!D.accounts.some(x => x.id === a.id)) { D.accounts.push(a); D.contacts.set(a.id, []); na++; }
  }
  for (const [aid, list] of Object.entries(p.contacts || {})) {
    if (!/^[0-9a-f]{32}$/.test(aid) || !D.contacts.has(aid) || !Array.isArray(list)) continue;
    const mine = D.contacts.get(aid);
    for (const c of list) {
      try {
        const k = await checkPub(c.pub);
        if (k.id === aid || mine.some(x => x.id === k.id)) continue;
        mine.push({ id: k.id, name: String(c.name || 'contact').slice(0, 40), pub: b64u.enc(k.raw), added: +c.added || Date.now(), unread: 0, last: +c.last || 0 }); nc++;
      } catch (e) { /* skip bad entry */ }
    }
  }
  for (const [key, conv] of Object.entries(p.convs || {})) {
    const [aid, cid] = key.split(':');
    if (!/^[0-9a-f]{32}$/.test(aid || '') || !/^[0-9a-f]{32}$/.test(cid || '') || !conv || !Array.isArray(conv.msgs)) continue;
    if (!(D.contacts.get(aid) || []).some(c => c.id === cid)) continue;
    const mine = getConv(aid, cid);
    for (const m of conv.msgs) {
      if (!m || typeof m.id !== 'string' || typeof m.text !== 'string' || mine.msgs.some(x => x.id === m.id)) continue;
      mine.msgs.push({ id: m.id.slice(0, 32), ts: +m.ts || 0, sts: +m.sts || 0, dts: +m.dts || 0, dir: ['in', 'out', 'sys'].includes(m.dir) ? m.dir : 'in', text: m.text.slice(0, 4000), st: m.st === 'sent' ? 'sent' : (m.dir === 'out' ? 'pending' : 'recv'), kind: ['invite', 'sys'].includes(m.kind) ? m.kind : 'text' }); nm++;
    }
    mine.msgs.sort((x, y) => x.ts - y.ts);
  }
  if (p.settings && typeof p.settings === 'object') for (const k of Object.keys(DEFAULTS)) if (k !== 'last' && typeof p.settings[k] === typeof DEFAULTS[k]) D.settings[k] = p.settings[k];
  saveAccounts(); saveSettings();
  for (const a of D.accounts) { saveContacts(a.id); for (const c of D.contacts.get(a.id)) saveConv(convKey(a.id, c.id)); }
  applySettings(); renderAccounts(); renderContacts(); renderConv(); renderInfo();
  if (!M.acct && D.accounts[0]) await selectAccount(D.accounts[0].id);
  return { na, nc, nm };
}
async function importText(text, name) {
  let f = null;
  try { f = JSON.parse(text); } catch (e) { /* maybe a bare contact code */ }
  if (!f) { const c = await addContact(text); toast('Added ' + c.name); return; }
  if (f.kind === 'pm-contact') { const c = await addContact(JSON.stringify(f)); toast('Added ' + c.name); return; }
  if (f.kind !== 'pm-account' && f.kind !== 'pm-backup') throw new Error('Unrecognised file' + (name ? ' (' + name + ')' : ''));
  let data = f.data;
  if (f.enc) {
    const r = await ask('Passphrase for this file', [{ key: 'p', type: 'password', label: 'Passphrase' }], 'Decrypt');
    if (!r) return;
    try { data = await decryptFile(f, r.p); } catch (e) { throw new Error('Wrong passphrase or damaged file'); }
  }
  const res = await mergePayload(data || {});
  toast('Imported ' + res.na + ' account(s), ' + res.nc + ' contact(s), ' + res.nm + ' message(s).');
}
$('btnImport').onclick = $('dropAcct').onclick = () => { if ($('msgr').hidden) return; $('importIn').click(); };
$('dropAcct').onkeydown = e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); $('importIn').click(); } };
$('importIn').onchange = e => { const fl = Array.from(e.target.files); e.target.value = ''; if (fl.length) importFiles(fl); };
async function importFiles(files) {
  for (const f of files) {
    try {
      if (f.size > 200 * 1024 * 1024) throw new Error('File too large');
      await importText(await f.text(), f.name);
    } catch (e) { toast('Import failed: ' + (e.message || e), 'error'); }
  }
}

/* ---------- drag and drop: left side imports, middle sends files ---------- */
const hasFiles = e => e.dataTransfer && Array.from(e.dataTransfer.types || []).includes('Files');
let dragZone = null;
function zoneOf(e) { const t = e.target && e.target.closest ? e.target : null; return t && t.closest('.col.left') ? 'left' : t && t.closest('.col.mid') ? 'mid' : null; }
window.addEventListener('dragover', e => {
  if ($('msgr').hidden) return;
  e.preventDefault();
  const z = zoneOf(e);
  if (z !== dragZone) {
    dragZone = z;
    $('dropAcct').classList.toggle('over', z === 'left');
    $('dropveil').hidden = !(z === 'mid' && hasFiles(e) && curContact());
    $('dropveil').textContent = 'Drop to send to ' + (curContact() ? curContact().name : '');
  }
});
window.addEventListener('dragleave', e => { if (!e.relatedTarget) { dragZone = null; $('dropveil').hidden = true; $('dropAcct').classList.remove('over'); } });
window.addEventListener('drop', async e => {
  if ($('msgr').hidden) return;
  e.preventDefault();
  const z = zoneOf(e);
  dragZone = null; $('dropveil').hidden = true; $('dropAcct').classList.remove('over');
  const dt = e.dataTransfer;
  if (!dt) return;
  if (z === 'left') {
    if (dt.files && dt.files.length) await importFiles(Array.from(dt.files));
    else { const t = dt.getData('text'); if (t) { try { await importText(t); } catch (x) { toast('Import failed: ' + (x.message || x), 'error'); } } }
  } else if (z === 'mid' && dt.files && dt.files.length) {
    const files = [];
    for (const it of Array.from(dt.items || [])) {
      const en = it.webkitGetAsEntry && it.webkitGetAsEntry();
      if (en && en.isDirectory) { toast('Folders are not supported; drop individual files.', 'warn'); continue; }
      const f = it.getAsFile && it.getAsFile(); if (f) files.push(f);
    }
    if (files.length) sendFiles(files);
  }
});

/* ---------- settings ---------- */
$('btnSet').onclick = () => {
  modal('Settings', (body, close) => {
    const s = D.settings;
    const grp = t => body.append(el('div', 'grp', t));
    const field = (label, help, input) => { body.append(el('label', null, label)); body.append(input); if (help) body.append(el('p', 'help', help)); return input; };
    const check = (label, help, key, fn) => {
      const row = el('label', 'row2'), c = el('input'); c.type = 'checkbox'; c.checked = !!s[key];
      row.append(c, document.createTextNode(label)); body.append(row); if (help) body.append(el('p', 'help', help));
      c.onchange = async () => { s[key] = c.checked; if (fn) await fn(c); saveSettings(); applySettings(); };
    };
    grp('Appearance');
    const th = el('select'); for (const [v, t] of [['dark', 'Dark'], ['light', 'Light'], ['system', 'Follow system']]) { const o = el('option', null, t); o.value = v; th.append(o); } th.value = s.theme;
    th.onchange = () => { s.theme = th.value; saveSettings(); applySettings(); };
    field('Theme', 'Colour scheme of the whole app.', th);
    const fs = el('input'); fs.type = 'number'; fs.min = 11; fs.max = 22; fs.value = s.font;
    fs.onchange = () => { s.font = Math.max(11, Math.min(22, +fs.value || 14)); saveSettings(); applySettings(); };
    field('Text size (px)', 'Base font size, 11 to 22.', fs);
    grp('Security');
    const al = el('input'); al.type = 'number'; al.min = 0; al.max = 600; al.value = s.autoLock;
    al.onchange = () => { s.autoLock = Math.max(0, Math.min(600, +al.value || 0)); saveSettings(); armIdle(); };
    field('Auto-lock after (minutes of inactivity, 0 = never)', 'Locking wipes decrypted data and keys from memory and asks for the passphrase again. Connections are closed while locked.', al);
    const row = el('div', 'acts');
    const pb = el('button', null, 'Change passphrase'), lb = el('button', null, 'Lock now');
    pb.onclick = async () => {
      const r = await ask('Change passphrase', [
        { key: 'a', type: 'password', label: 'New passphrase', check: v => v.length >= 8 ? '' : 'Use at least 8 characters' },
        { key: 'b', type: 'password', label: 'Repeat', check: (v, o) => v === o.a ? '' : 'The two differ' }], 'Re-encrypt everything');
      if (!r) return;
      try { await rekey(r.a); toast('Passphrase changed. All local data was re-encrypted.'); } catch (e) { toast('Failed: ' + e.message, 'error'); }
    };
    lb.onclick = () => lockNow();
    row.append(pb, lb); body.append(row);
    const rem = el('label', 'row2'), rc = el('input'); rc.type = 'checkbox'; rem.append(rc, document.createTextNode('Stay unlocked on this device (do not ask for the passphrase after restarting the browser)'));
    Vault.isRemembered().then(v => { rc.checked = v; });
    rc.onchange = async () => { try { await Vault.remember(rc.checked); toast(rc.checked ? 'This browser will open your data without the passphrase.' : 'The passphrase is required again after a restart.'); } catch (e) { rc.checked = !rc.checked; toast('Could not change this: ' + e.message, 'error'); } };
    body.append(rem, el('p', 'help', 'The passphrase itself is never stored. The browser keeps the derived (unreadable) keys, so anyone who can use this browser profile can open your messages and keys. Leave it off on shared computers. "Lock now" and auto-lock still ask for the passphrase once, until the browser is restarted.'));
    grp('Notifications and ringing');
    check('Desktop notifications for new messages', 'Shown by this browser while the app is open in the background. Needs your permission.', 'notify', async c => {
      if (c.checked && 'Notification' in window && Notification.permission !== 'granted') {
        const p = await Notification.requestPermission();
        if (p !== 'granted') { c.checked = false; s.notify = false; toast('Notification permission was not granted.', 'warn'); } else pushSetup();
      } else if (c.checked && !('Notification' in window)) { c.checked = false; s.notify = false; toast('This browser does not support notifications.', 'warn'); }
    });
    check('Ring loudly when a contact starts a meeting', 'Plays a ringtone and shows a notification until you join or dismiss. Browsers only allow sound after you have clicked or typed in the page once.', 'ring');
    const rv = el('input'); rv.type = 'range'; rv.min = 0; rv.max = 100; rv.value = s.ringVol;
    rv.onchange = () => { s.ringVol = +rv.value; saveSettings(); };
    field('Ring volume', 'Relative to your device volume.', rv);
    const tr = el('button', null, 'Test ring'); tr.onclick = () => { Ring.start(3); };
    body.append(tr);
    check('Play a short sound when a message arrives', 'A very short chime. Browsers only allow sound after you have clicked or typed in the page once.', 'sound');
    check('Wake me when the app is closed (push)', ICE.vapid ? 'The server sends a content-free nudge to this device so you get a notification even with the app closed. The server remembers your push address only in memory. On iPhone/iPad it works only for the app added to the Home Screen (Share > Add to Home Screen), iOS 16.4 or newer.' : 'This server has push switched off.', 'push', async c => { if (c.checked) { s.push = true; pushSetup(); } else pushOff(); });
    check('Accept message requests from people who added me', 'Someone whose contact code you have, or who has yours, can start a chat even if you have not added them. They appear as a "request" and cannot reach you again once blocked. Turn off to ignore everyone who is not in your contacts.', 'requests');
    if ((s.blocked || []).length) { const bk = el('button', null, 'Clear block list (' + s.blocked.length + ')'); bk.onclick = () => { s.blocked = []; saveSettings(); bk.remove(); toast('Block list cleared'); }; body.append(bk); }
    const ps = el('p', 'help', 'Background notifications (app closed): checking...'); body.append(ps);
    pushStatus().then(t => { ps.textContent = 'Notifications when the app is closed: ' + t; });
    const tp = el('button', null, 'Send a test push'); body.append(tp);
    tp.onclick = () => { wsSend({ type: 'push-test' }); toast('Test push requested...'); clearTimeout(M.ptTimer); M.ptTimer = setTimeout(() => toast('No answer from the server yet.', 'warn'), 10000); };
    check('Remind me while messages stay unread', 'Repeats a short sound (and the notification, when this page is in the background) until you open the unread chat. The tab icon shows the unread badge meanwhile.', 'repeat');
    const rs = el('input'); rs.type = 'number'; rs.min = 1; rs.max = 600; rs.step = 1; rs.value = s.repeatSec;
    rs.onchange = () => { s.repeatSec = Math.max(1, Math.min(600, Math.round(+rs.value) || 120)); rs.value = s.repeatSec; saveSettings(); applySettings(); };
    field('Reminder interval (seconds, 1 to 600 = 10 minutes)', 'Default 120 (2 minutes). Browsers slow timers of background tabs, so very short intervals may fire a little late there.', rs);
    check('Show message text in notifications', 'Off by default: the notification only says "New message", so shoulder-surfers and notification logs learn nothing.', 'preview');
    grp('Offline delivery');
    check('Use the server\'s offline queue when a contact is offline', ICE.queue > 0 ? 'This server keeps up to ' + ICE.queue + ' encrypted messages per sender and recipient pair until the recipient comes online. Turn off to send directly only: messages then wait on this device until both of you are online. You can override this per contact.' : 'This server has its offline queue switched off, so messages always wait on this device until both of you are online.', 'queue');
    grp('Connection');
    check('Hide my IP address: use the relay only', ICE.relay ? 'Forces all traffic through the server\'s TURN relay so contacts never see your IP. Slower. Applies to new connections.' : 'This server has no TURN relay configured, so this option would prevent any connection. Ask the operator to set one up.', 'relayOnly');
    body.append(el('p', 'help', 'STUN/TURN servers offered by this server: ' + (ICE.servers.map(x => [].concat(x.urls).join(', ')).join(' | ') || 'none')));
    grp('Diagnostics');
    check('Log message delivery details to the browser console', 'Follows each message through connection, signalling, direct channel, server queue and delivery, on this device. No message text or keys are logged. Open the console with F12.', 'log');
    const lr = el('div', 'acts'), lc = el('button', null, 'Copy log'), lv = el('button', null, 'View log');
    lc.onclick = () => copyText(Log.text(), 'Log copied (' + Log.buf.length + ' lines)');
    lv.onclick = () => modal('Delivery log', b => { const t = el('textarea'); t.value = Log.text(); t.readOnly = true; t.style.height = '55vh'; t.style.fontFamily = 'monospace'; t.style.fontSize = '11px'; b.append(t); t.scrollTop = t.scrollHeight; });
    const ld = el('button', null, 'Save diagnostics file'); ld.onclick = () => saveDiag(); lr.append(lc, lv, ld); body.append(lr);
    const sh = el('p', 'help', 'Storage: checking...'); body.append(sh);
    storageHealth().then(h => { sh.textContent = 'Storage: ' + (h.persisted ? 'kept by the browser (persistent)' : 'NOT guaranteed by the browser') + ' · used ' + h.usedKB + ' KB of ' + h.quotaMB + ' MB' + (h.smallQuota ? ' · small quota: private window?' : '') + ' · ' + h.origin; });
    grp('Data');
    const dr = el('div', 'acts');
    const ex = el('button', null, 'Export everything'), im = el('button', null, 'Import file'), er = el('button', 'danger', 'Erase all local data');
    const pick = el('input'); pick.type = 'file'; pick.multiple = true; pick.hidden = true; body.append(pick);
    ex.onclick = () => { close(); exportAll(); };
    im.onclick = () => pick.click();
    pick.onchange = () => { const fl = Array.from(pick.files); close(); importFiles(fl); };
    er.onclick = async () => { if (await confirmBox('Erase everything?', 'Deletes all accounts (including private keys), contacts and history from this browser.', 'Erase')) { await Vault.wipe(); location.reload(); } };
    dr.append(ex, im, er); body.append(dr);
    body.append(el('p', 'help', 'Transferred files are never stored. Export covers keys, contacts, history and settings, optionally encrypted with a passphrase.'));
  });
};
$('btnLock').onclick = () => lockNow();

/* ---------- boot (messenger) ---------- */
async function msgrBoot() {
  const fromLink = (() => { const m = /[#&]add=([^&]+)/.exec(location.hash); if (!m) return null; try { const c = decodeURIComponent(m[1]).slice(0, 700); history.replaceState(null, '', location.pathname); return c; } catch (e) { return null; } })();
  if (fromLink) ADD_PENDING = fromLink;
  if (!(await acquireSession())) {
    lockScreen('blocked');
    if (fromLink && addChan) { addChan.postMessage({ add: fromLink }); ADD_PENDING = null; $('lockText').textContent = 'The contact was sent to the Private Messenger window that is already open: answer the question there. You can close this tab.'; }
    return;
  }
  await diagBoot();
  await Vault.open();
  diagStats(); clearInterval(Diag.timer); Diag.timer = setInterval(diagStats, 30000);
  const set = await Vault.isSetUp();
  let locked = false;
  try { locked = !!sessionStorage.getItem('pm-locked'); } catch (e) { /* ignore */ }
  if (set && !locked && await Vault.tryRemembered()) { await afterUnlock(); return; }
  let had = false;
  try { had = !set && !!localStorage.getItem('pm-vault'); } catch (e) { /* ignore */ }
  lockScreen(set ? 'unlock' : 'setup');
  if (had) {
    Log.err('storage', 'this browser held a vault before, but it is GONE: the browser deleted the site data', await storageHealth());
    $('lockText').textContent = 'The data saved here earlier is gone: this browser deleted it (a private or guest window, "clear site data on exit", a cleaner extension, or "Clear browsing data"). Import your backup after creating a new vault, and see Settings > Diagnostics. ' + $('lockText').textContent;
  }
  if (set) { try { $('lockRemember').checked = await Vault.isRemembered(); } catch (e) { /* ignore */ } }
}

/* ====================================================================== meeting room (guest mode: nothing is stored) */
const R = { sinkId: '', micId: '', camId: '', host: '', id: '', name: '', ws: null, myId: null, links: new Map(), local: new Map(), cam: null, scr: null, fatal: false, leaving: false, retry: 0, lastScr: null, mine: {}, insBusy: false, insTimer: null };
function rToast(m, k) { toast(m, k); }
function rLog(who, text, cls) {
  const log = $('rlog'), d = el('div', 'msg' + (cls ? ' ' + cls : ''));
  if (cls !== 'sys') d.append(el('div', 'meta', who + ' · ' + fmtDT(Date.now())));
  d.append(document.createTextNode(text));
  if (cls === 'sys') d.style.whiteSpace = 'normal';
  log.append(d); log.scrollTop = log.scrollHeight;
}
function renderPeerbar() {
  const bar = $('peerbar'); bar.textContent = '';
  for (const l of R.links.values()) { const c = el('span', 'chip'); c.append(el('span', 'dot ' + l.state), document.createTextNode(l.name + ' · ' + l.state)); bar.append(c); }
  if (!R.links.size) bar.append(el('span', 'chip', 'Waiting for others to join...'));
}
function makeTile(label, o) {
  o = o || {};
  const root = el('div', 'tile' + (o.mirror ? ' mirror' : '')), video = el('video'), av = el('div', 'av'), cap = el('div', 'cap', label);
  video.autoplay = true; video.playsInline = true; video.muted = !!o.muted;
  root.append(video, av, cap);
  const t = { root, video, av, cap, audioOff: false, videoOff: false };
  t.setLabel = s => { cap.textContent = s; av.textContent = (s || '?').trim().charAt(0).toUpperCase(); };
  t.setLabel(label);
  t.apply = () => {
    const s = video.srcObject;
    if (!s) return;
    s.getAudioTracks().forEach(tr => { tr.enabled = !t.audioOff; });
    s.getVideoTracks().forEach(tr => { tr.enabled = !t.videoOff; });
    av.hidden = !!(!t.videoOff && s.getVideoTracks().some(tr => tr.readyState === 'live' && !tr.muted));
  };
  if (o.remote) {
    const ctl = el('div', 'tc'), bA = el('button', 'small', 'Mute audio'), bV = el('button', 'small', 'Hide video'), bF = el('button', 'small', 'Fullscreen');
    bA.onclick = () => { t.audioOff = !t.audioOff; bA.textContent = t.audioOff ? 'Unmute audio' : 'Mute audio'; t.apply(); };
    bV.onclick = () => { t.videoOff = !t.videoOff; bV.textContent = t.videoOff ? 'Show video' : 'Hide video'; t.apply(); };
    bF.onclick = () => { if (root.requestFullscreen) root.requestFullscreen().catch(() => {}); };
    ctl.append(bA, bV, bF);
    if (o.link) {
      const l = o.link, bVol = el('button', 'small', 'Volume'), pop = el('div', 'volpop'); pop.hidden = true;
      const slider = (label, init, max, set) => {
        const w = el('label', null, label), i = el('input'), v = el('span', 'dim', Math.round(init * 100) + '%');
        i.type = 'range'; i.min = 0; i.max = max; i.value = Math.round(init * 100);
        i.oninput = () => { set(i.value / 100); v.textContent = i.value + '%'; };
        w.append(i, v); return w;
      };
      pop.append(slider('Hear ' + l.name + ' (speaker volume for them)', l.inVol == null ? 1 : l.inVol, 100, v => RA.setIn(l, v)),
        slider('Send my voice to ' + l.name + ' (microphone volume for them)', l.outVol == null ? 1 : l.outVol, 150, v => RA.setOut(l, v)));
      bVol.onclick = () => { pop.hidden = !pop.hidden; };
      ctl.append(bVol); root.append(pop);
    }
    root.append(ctl);
  }
  if (R.sinkId && video.setSinkId) video.setSinkId(R.sinkId).catch(() => {});
  $('grid').append(root);
  return t;
}
/* Room audio. Incoming: each remote tile's <video>.volume = (that person's slider) x (speaker master).
   Outgoing: the microphone goes through a master gain (mic input volume) and then one gain node PER participant, each
   feeding its own track on that participant's connection, so you can turn your voice down for one person only. */
const RA = {
  ctx: null, micGain: null, src: null, micVol: 1, speaker: 1,
  ensure() {
    if (!this.ctx) {
      const AC = window.AudioContext || window.webkitAudioContext;
      if (!AC) return false;
      this.ctx = new AC(); this.micGain = this.ctx.createGain(); this.micGain.gain.value = this.micVol;
    }
    if (this.ctx.state === 'suspended') this.ctx.resume();
    return true;
  },
  attachMic(track) {
    if (!this.ensure()) return;
    this.detachSrc();
    this.src = this.ctx.createMediaStreamSource(new MediaStream([track])); this.src.connect(this.micGain);
  },
  detachSrc() { if (this.src) { try { this.src.disconnect(); } catch (e) { /* ignore */ } this.src = null; } },
  outTrack(l) {  // the track we send to ONE participant
    if (!this.ctx) return null;
    if (!l.outNode) {
      const g = this.ctx.createGain(), d = this.ctx.createMediaStreamDestination();
      g.gain.value = l.outVol == null ? 1 : l.outVol; this.micGain.connect(g); g.connect(d); l.outNode = { g, d };
    }
    return l.outNode.d.stream.getAudioTracks()[0];
  },
  dropOut(l) { if (l.outNode) { try { l.outNode.g.disconnect(); this.micGain.disconnect(l.outNode.g); } catch (e) { /* ignore */ } l.outNode = null; } },
  setMicVol(v) { this.micVol = v; if (this.micGain) this.micGain.gain.value = v; },
  setOut(l, v) { l.outVol = v; if (l.outNode) l.outNode.g.gain.value = v; },
  setIn(l, v) { l.inVol = v; this.applyIn(l); },
  setSpeaker(v) { this.speaker = v; for (const l of R.links.values()) this.applyIn(l); },
  applyIn(l) { if (l.tiles) for (const t of l.tiles.values()) t.video.volume = Math.max(0, Math.min(1, (l.inVol == null ? 1 : l.inVol) * this.speaker)); }
};
const sendTrackFor = (l, key, track) => (key === 'mic' && RA.ctx ? (RA.outTrack(l) || track) : track);
let myTile = null, myScreenTile = null;
function refreshLocalTiles() {
  if (!myTile) myTile = makeTile('You', { muted: true, mirror: true });
  const cam = R.local.has('cam');
  myTile.video.srcObject = cam ? R.cam : null;
  myTile.av.hidden = cam;
  myTile.setLabel('You (' + R.name + ')');
  const sharing = R.local.has('screenV');
  if (sharing && !myScreenTile) { myScreenTile = makeTile('Your screen', { muted: true }); myScreenTile.root.classList.add('screen'); myScreenTile.video.srcObject = R.scr; myScreenTile.av.hidden = true; }
  else if (!sharing && myScreenTile) { myScreenTile.root.remove(); myScreenTile = null; }
}
function renderRemoteTiles(l) {
  l.tiles = l.tiles || new Map();
  for (const [sid, t] of l.tiles) { const s = l.streams.get(sid); if (!s || !s.getTracks().length) { t.root.remove(); l.tiles.delete(sid); } }
  for (const [sid, s] of l.streams) {
    if (!s.getTracks().length) continue;
    let t = l.tiles.get(sid);
    if (!t) { t = makeTile(l.name, { remote: true, link: l }); l.tiles.set(sid, t); RA.applyIn(l); }
    if (t.video.srcObject !== s) { t.video.srcObject = s; t.video.play().catch(() => {}); }
    const scr = sid === l.screenId;
    t.root.classList.toggle('screen', scr);
    t.setLabel(l.name + (scr ? ' (screen)' : ''));
    t.apply();
  }
}
const roomXferUi = { row: null, event: null };
roomXferUi.row = xferRowIn($('rxfers'));
function addRoomPeer(pid, initiator) {
  if (R.links.has(pid)) return R.links.get(pid);
  const link = new Link(pid, {
    initiator, polite: R.myId > pid, name: 'guest-' + pid.slice(0, 4), myName: () => R.name,
    extra: () => ({ screen: R.local.has('screenV') ? R.scr.id : null }),
    signal: d => { if (R.ws && R.ws.readyState === 1) R.ws.send(JSON.stringify({ type: 'signal', to: pid, data: d })); },
    onstate: l => { if (l.state === 'connected' && !l.announced) { l.announced = true; rLog('', l.name + ' connected (encrypted)', 'sys'); } renderPeerbar(); },
    ongiveup: l => rToast('Cannot reach ' + l.name + ' directly. A strict NAT or firewall is probably blocking peer-to-peer and this server has no TURN relay.', 'error'),
    onhello: (l, m) => { l.screenId = m.extra && typeof m.extra.screen === 'string' ? m.extra.screen : null; renderPeerbar(); renderRemoteTiles(l); },
    onctl: (m, l) => {
      if (m.t === 'chat' && typeof m.text === 'string') rLog(l.name, m.text.slice(0, 4000));
      else if (m.t === 'screen') { l.screenId = typeof m.id === 'string' ? m.id : null; renderRemoteTiles(l); }
    },
    ontrack: (e, l) => {
      const s = e.streams[0] || new MediaStream([e.track]);
      if (l.streams.get(s.id) !== s) { l.streams.set(s.id, s); s.onremovetrack = s.onaddtrack = () => renderRemoteTiles(l); }
      e.track.onmute = e.track.onunmute = e.track.onended = () => renderRemoteTiles(l);
      renderRemoteTiles(l);
    }
  });
  link.xf = new Xfer(link, roomXferUi);
  for (const [k, v] of R.local) link.addLocal(k, sendTrackFor(link, k, v.track), v.stream);
  R.links.set(pid, link); renderPeerbar();
  return link;
}
function removeRoomPeer(pid) {
  const l = R.links.get(pid);
  if (!l) return;
  l.xf.abortAll('Peer left');
  if (l.tiles) for (const t of l.tiles.values()) t.root.remove();
  RA.dropOut(l); l.close(); R.links.delete(pid);
  rLog('', l.name + ' left', 'sys'); renderPeerbar();
}
function roomConnect() {
  const ws = new WebSocket(wsUrl('/ws/room/' + R.id));
  R.ws = ws; $('rconn').textContent = 'connecting'; $('rconn').className = 'pill warn';
  ws.onmessage = e => {
    let m; try { m = JSON.parse(e.data); } catch (x) { return; }
    if (!m || typeof m !== 'object' || ws !== R.ws) return;
    if (m.type === 'welcome') { if (R.host) ws.send(JSON.stringify({ type: 'host', key: R.host })); R.myId = m.id; $('rconn').textContent = 'in meeting'; $('rconn').className = 'pill ok'; for (const p of m.peers) addRoomPeer(p, true); }
    else if (m.type === 'peer-joined') { addRoomPeer(m.id, false); rLog('', 'Someone joined', 'sys'); }
    else if (m.type === 'peer-left') removeRoomPeer(m.id);
    else if (m.type === 'host-ok') $('bEnd').hidden = false;
    else if (m.type === 'ended') { R.fatal = true; $('rconn').textContent = 'meeting ended'; $('rconn').className = 'pill bad'; toast('The host ended this meeting.', 'warn'); setTimeout(() => $('bLeave').onclick(), 2500); }
    else if (m.type === 'signal') {
      let l = R.links.get(m.from); const d = m.data || {};
      if (!l && d.description && d.description.type === 'offer') l = addRoomPeer(m.from, false);
      if (l) l.onSignal(d);
    } else if (m.type === 'error') {
      R.fatal = true; $('rconn').className = 'pill bad';
      $('rconn').textContent = m.reason === 'full' ? 'room full' : m.reason === 'not-found' ? 'meeting ended' : 'error';
      toast(m.reason === 'full' ? 'This meeting is full (max ' + ICE.maxPeers + ' people).' : m.reason === 'not-found' ? 'This meeting no longer exists. Ask the host for a new link.' : 'Server error: ' + m.reason, 'error');
    }
  };
  ws.onclose = () => {
    if (R.leaving || ws !== R.ws) return;
    for (const p of Array.from(R.links.keys())) removeRoomPeer(p);
    R.myId = null;
    if (R.fatal) return;
    $('rconn').textContent = 'signaling lost, retrying'; $('rconn').className = 'pill warn';
    setTimeout(roomConnect, Math.min(15000, 1000 * Math.pow(2, R.retry++)));
  };
  ws.onopen = () => { R.retry = 0; };
}
function afterRoomLocal() {
  $('bMic').classList.toggle('on', R.local.has('mic'));
  $('bCam').classList.toggle('on', R.local.has('cam'));
  $('bScr').classList.toggle('on', R.local.has('screenV'));
  refreshLocalTiles();
  const sid = R.local.has('screenV') ? R.scr.id : null;
  if (sid !== R.lastScr) { R.lastScr = sid; for (const l of R.links.values()) l.sendCtl({ t: 'screen', id: sid }); }
}
function startLocal(key, track, stream) {
  stream.addTrack(track); R.local.set(key, { track, stream });
  track.onended = () => { if (key.startsWith('screen')) { stopLocal('screenA'); stopLocal('screenV'); } else stopLocal(key); };
  if (key === 'mic') RA.attachMic(track);
  for (const l of R.links.values()) l.addLocal(key, sendTrackFor(l, key, track), stream);
  afterRoomLocal();
}
function stopLocal(key) {
  const v = R.local.get(key);
  if (!v) return;
  R.local.delete(key); v.track.onended = null; v.track.stop(); v.stream.removeTrack(v.track);
  for (const l of R.links.values()) l.removeLocal(key);
  if (key === 'mic') { RA.detachSrc(); for (const l of R.links.values()) RA.dropOut(l); }
  afterRoomLocal();
}
function mediaError(what, e) {
  const n = e && e.name;
  toast(n === 'NotAllowedError' || n === 'SecurityError' ? 'Permission denied for ' + what + '. Allow it via the lock icon in the address bar and try again.'
    : n === 'NotFoundError' || n === 'OverconstrainedError' ? 'No ' + what + ' found on this device.'
    : n === 'NotReadableError' || n === 'AbortError' ? 'The ' + what + ' is busy (used by another app?).'
    : 'Could not start ' + what + ': ' + ((e && e.message) || e), 'error');
}
const haveMedia = fn => { if (navigator.mediaDevices && navigator.mediaDevices[fn]) return true; toast('Media capture needs HTTPS and a modern browser.', 'error'); return false; };
$('bMic').onclick = async () => {
  if (R.local.has('mic')) return stopLocal('mic');
  if (!haveMedia('getUserMedia')) return;
  try { const s = await navigator.mediaDevices.getUserMedia({ audio: { echoCancellation: true, noiseSuppression: true, autoGainControl: true, ...(R.micId ? { deviceId: { exact: R.micId } } : {}) } }); startLocal('mic', s.getAudioTracks()[0], R.cam); } catch (e) { mediaError('microphone', e); }
};
$('bCam').onclick = async () => {
  if (R.local.has('cam')) return stopLocal('cam');
  if (!haveMedia('getUserMedia')) return;
  try { const s = await navigator.mediaDevices.getUserMedia({ video: { width: { ideal: 1280 }, height: { ideal: 720 }, ...(R.camId ? { deviceId: { exact: R.camId } } : {}) } }); startLocal('cam', s.getVideoTracks()[0], R.cam); } catch (e) { mediaError('camera', e); }
};
$('bScr').onclick = async () => {
  if (R.local.has('screenV')) { stopLocal('screenA'); stopLocal('screenV'); return; }
  if (!haveMedia('getDisplayMedia')) return;
  try {
    const s = await navigator.mediaDevices.getDisplayMedia({ video: true, audio: true });
    s.getAudioTracks().forEach(t => startLocal('screenA', t, R.scr));
    startLocal('screenV', s.getVideoTracks()[0], R.scr);
  } catch (e) { if (e && e.name === 'NotAllowedError') toast('Screen sharing was cancelled or denied.', 'warn'); else mediaError('screen capture', e); }
};
/* ---------- audio / video device selection and master volumes ---------- */
async function switchDevice(kind, id) {  // swap the device of a running mic or camera without leaving the meeting
  if (kind === 'mic') {
    const old = R.local.get('mic'); if (!old) return;
    const s = await navigator.mediaDevices.getUserMedia({ audio: { echoCancellation: true, noiseSuppression: true, autoGainControl: true, deviceId: { exact: id } } });
    const t = s.getAudioTracks()[0];
    old.track.onended = null; old.track.stop(); old.stream.removeTrack(old.track); t.onended = () => stopLocal('mic');
    old.stream.addTrack(t); R.local.set('mic', { track: t, stream: old.stream }); RA.attachMic(t);  // per-person sender tracks stay: no renegotiation
  } else if (R.local.has('cam')) {
    const s = await navigator.mediaDevices.getUserMedia({ video: { width: { ideal: 1280 }, height: { ideal: 720 }, deviceId: { exact: id } } });
    stopLocal('cam'); startLocal('cam', s.getVideoTracks()[0], R.cam);
  }
}
$('bAudio').onclick = () => {
  if (!navigator.mediaDevices || !navigator.mediaDevices.enumerateDevices) { toast('This browser cannot list audio devices here (needs HTTPS).', 'error'); return; }
  modal('Audio and video settings', body => {
    const box = el('div'); body.append(box);
    const slider = (label, help, max, init, set) => {
      const w = el('div'), i = el('input'), v = el('span', 'dim', Math.round(init * 100) + '%');
      i.type = 'range'; i.min = 0; i.max = max; i.value = Math.round(init * 100);
      i.oninput = () => { set(i.value / 100); v.textContent = i.value + '%'; };
      w.append(el('label', null, label), i, v, el('p', 'help', help)); return w;
    };
    const build = async () => {
      let list = [];
      try { list = await navigator.mediaDevices.enumerateDevices(); } catch (e) { /* denied */ }
      box.textContent = '';
      const pick = (label, kind, cur, onpick, note) => {
        const sel = el('select'), items = list.filter(d => d.kind === kind);
        const none = el('option', null, items.length ? 'System default' : 'None found'); none.value = ''; sel.append(none);
        items.forEach((d, n) => { const o = el('option', null, d.label || label + ' ' + (n + 1)); o.value = d.deviceId; sel.append(o); });
        sel.value = items.some(d => d.deviceId === cur) ? cur : '';
        sel.disabled = !items.length;
        sel.onchange = async () => { try { await onpick(sel.value); } catch (e) { mediaError(label.toLowerCase(), e); } };
        box.append(el('label', null, label), sel);
        if (note) box.append(el('p', 'help', note));
        if (items.length && !items[0].label) box.append(el('p', 'help', 'Names appear after you have allowed the microphone or camera once.'));
      };
      pick('Microphone', 'audioinput', R.micId, async id => { R.micId = id; if (R.local.has('mic') && id) await switchDevice('mic', id); else if (R.local.has('mic')) { stopLocal('mic'); $('bMic').click(); } });
      const canSink = !!(window.HTMLMediaElement && HTMLMediaElement.prototype.setSinkId);
      pick('Speakers / headphones', 'audiooutput', R.sinkId, async id => { R.sinkId = id; for (const v of document.querySelectorAll('#grid video')) if (v.setSinkId) await v.setSinkId(id); },
        canSink ? '' : 'This browser cannot choose the output device (Chrome, Edge and Opera can). It plays through the system default; change that in your operating system.');
      pick('Camera', 'videoinput', R.camId, async id => { R.camId = id; if (R.local.has('cam') && id) await switchDevice('cam', id); });
      box.append(slider('Microphone input volume', 'How loud your voice is before it is sent to anyone. Each person can also be set separately (Volume on their tile).', 200, RA.micVol, v => RA.setMicVol(v)),
        slider('Speaker output volume', 'Overall loudness of everyone you hear. Each person has their own slider on their tile (Volume).', 100, RA.speaker, v => RA.setSpeaker(v)));
    };
    RA.ensure();
    build();
    navigator.mediaDevices.ondevicechange = build;
  }, () => { navigator.mediaDevices.ondevicechange = null; });
};
$('bLink').onclick = () => copyText(location.origin + '/r/' + R.id, 'Meeting link copied. Anyone with it can join.');
$('bEnd').onclick = () => { if (confirm('End this meeting for everyone?')) { try { R.ws.send(JSON.stringify({ type: 'end' })); } catch (e) { /* ignore */ } } };
$('bLeave').onclick = () => {
  R.leaving = true;
  try { R.ws.close(); } catch (e) { /* ignore */ }
  for (const k of Array.from(R.local.keys())) stopLocal(k);
  for (const l of R.links.values()) l.close();
  window.close();
  setTimeout(() => { location.href = '/'; }, 150);
};
$('rform').onsubmit = e => {
  e.preventDefault();
  const text = $('rin').value.trim();
  if (!text) return;
  let n = 0;
  for (const l of R.links.values()) if (l.authed && l.sendCtl({ t: 'chat', text })) n++;
  if (!n) toast('Nobody is connected to receive this yet.', 'warn');
  rLog(R.name, text, 'out'); $('rin').value = '';
};
function roomSendFiles(files) {
  const ls = Array.from(R.links.values()).filter(l => l.xf.ready());
  if (!ls.length) { toast('Nobody is connected yet.', 'warn'); return; }
  for (const f of files) for (const l of ls) l.xf.offer(f);
}
$('rfile').onchange = e => { roomSendFiles(Array.from(e.target.files)); e.target.value = ''; };
window.addEventListener('dragenter', e => { if (!$('room').hidden && hasFiles(e)) { $('dropveil').textContent = 'Drop to send to everyone'; $('dropveil').hidden = false; } });
window.addEventListener('dragover', e => { if (!$('room').hidden && hasFiles(e)) e.preventDefault(); });
window.addEventListener('dragleave', e => { if (!$('room').hidden && !e.relatedTarget) $('dropveil').hidden = true; });
window.addEventListener('drop', e => {
  if ($('room').hidden || $('rapp').hidden) return;
  e.preventDefault(); $('dropveil').hidden = true;
  const files = [];
  for (const it of Array.from((e.dataTransfer && e.dataTransfer.items) || [])) {
    const en = it.webkitGetAsEntry && it.webkitGetAsEntry();
    if (en && en.isDirectory) { toast('Folders are not supported; drop individual files.', 'warn'); continue; }
    const f = it.getAsFile && it.getAsFile(); if (f) files.push(f);
  }
  if (files.length) roomSendFiles(files);
});
async function refreshRoomInspector() {
  if (R.insBusy) return;
  R.insBusy = true;
  try {
    const body = $('rinsbody'); body.textContent = '';
    const me = icard('You (' + R.name + ')'); renderKV(me.kv, deviceRows(deviceInfo())); body.append(me.root);
    let txt = rowsToText('Meeting telemetry ' + fmtDT(Date.now()), []) + rowsToText('You (' + R.name + ')', deviceRows(deviceInfo()).map(r => [r[0], r[1], null]));
    for (const l of R.links.values()) {
      const c = icard(l.name); let rows;
      try { rows = linkRows(l, await readLink(l)); rows.push(['Their device', null], ...deviceRows(l.device)); } catch (e) { rows = [['Closed', 'connection ended', null]]; }
      renderKV(c.kv, rows); body.append(c.root); txt += rowsToText(l.name, rows.map(r => [r[0], r[1], null]));
    }
    R.insText = txt;
  } finally { R.insBusy = false; }
}
function toggleRoomInspector(open) {
  const box = $('rinspect');
  box.hidden = open === undefined ? !box.hidden : !open;
  $('bIns').classList.toggle('on', !box.hidden);
  clearInterval(R.insTimer);
  if (!box.hidden) { refreshRoomInspector(); R.insTimer = setInterval(refreshRoomInspector, 1500); }
}
$('bIns').onclick = () => toggleRoomInspector();
$('rinsClose').onclick = () => toggleRoomInspector(false);
$('rinsCopy').onclick = () => copyText(R.insText || '', 'Telemetry copied to the clipboard');

function roomBoot(id) {
  R.id = id; R.cam = new MediaStream(); R.scr = new MediaStream();
  $('room').hidden = false;
  const nm = /[#&]n=([^&]*)/.exec(location.hash);
  if (nm) { try { $('rname').value = decodeURIComponent(nm[1]).slice(0, 24); } catch (e) { /* bad escape */ } }
  const hk = /[#&]h=([A-Za-z0-9_-]{16,64})/.exec(location.hash);
  if (hk) R.host = hk[1];
  history.replaceState(null, '', location.pathname);
  if (!window.RTCPeerConnection) $('rnote').textContent = 'This browser does not support WebRTC.';
  else if (!window.isSecureContext) $('rnote').textContent = 'This page is not served over HTTPS, so camera, microphone and screen sharing will be unavailable.';
  $('rjoinForm').onsubmit = async e => {
    e.preventDefault();
    if (!window.RTCPeerConnection) return;
    R.name = ($('rname').value.trim() || 'guest-' + hex(rnd(2))).slice(0, 24);
    await loadIce();
    $('rjoin').hidden = true; $('rapp').hidden = false;
    refreshLocalTiles(); renderPeerbar(); afterRoomLocal(); roomConnect();
  };
  setTimeout(() => $('rname').focus(), 30);
}

/* ====================================================================== boot */
(async function boot() {
  const m = /^\/r\/([A-Za-z0-9_-]{16,64})\/?$/.exec(location.pathname);
  if (m) { roomBoot(m[1]); }
  else if (!window.crypto || !crypto.subtle || !window.indexedDB) {
    $('lock').hidden = false; $('lockForm').hidden = true;
    $('lockText').textContent = 'This browser cannot encrypt local data here. Open the app over HTTPS (or on localhost) in a current browser.';
  } else await msgrBoot();
  if ('serviceWorker' in navigator) {
    navigator.serviceWorker.register('/sw.js').then(r => { SWI.ok = true; SWI.scope = r.scope; Log.i('sw', 'service worker registered', { scope: r.scope }); })
      .catch(e => { SWI.err = (e && e.name) + ': ' + (e && e.message); Log.err('sw', 'service worker NOT registered: ' + SWI.err + ' (self-signed/untrusted HTTPS certificate? then there is no push, no closed-app notifications, no offline shell)'); });
    navigator.serviceWorker.addEventListener('message', e => {
      const d = e.data || {};
      if (d.push) { Log.i('push', 'a push from the server arrived (the page is visible, so no notification was shown)'); toast('Push works: the server reached this device.'); }
      if (d.cid && M.acct && findContact(d.cid)) selectContact(d.cid);
    });
  } else Log.warn('sw', 'this browser has no service worker support');
})();
</script>
</body></html>"""


def _csp_hash(text):
    return "'sha256-%s'" % base64.b64encode(hashlib.sha256(text.encode("utf-8")).digest()).decode()


# The page is served with a CSP that only allows these exact inline blocks, so injected script cannot run.
PAGE = PAGE.replace("__BUILD__", BUILD).replace("/*__QR__*/", QR_JS)
STYLE_HASH = _csp_hash(re.search(r"<style>(.*?)</style>", PAGE, re.S).group(1))
SCRIPT_HASH = _csp_hash(re.search(r"<script>(.*?)</script>", PAGE, re.S).group(1))

SERVICE_WORKER = r"""'use strict';
// Caches only the app shell (code), never user data, so the messenger opens offline like an installed app.
const CACHE = 'pm-shell-v4', STATE = 'pm-state';
/* The unread counter on the app icon while the app is CLOSED: the page cannot run then, so the service worker keeps the
   count itself (in Cache Storage, because the worker is stopped between events) and sets the OS badge. */
async function setBadge(n) {
  try { await (await caches.open(STATE)).put('/__badge', new Response(String(n))); } catch (e) { /* ignore */ }
  try { if (self.navigator && navigator.setAppBadge) { if (n > 0) await navigator.setAppBadge(n); else await navigator.clearAppBadge(); } } catch (e) { /* not supported */ }
  return n;
}
async function getBadge() {
  try { const r = await (await caches.open(STATE)).match('/__badge'); return r ? (parseInt(await r.text(), 10) || 0) : 0; } catch (e) { return 0; }
}
// A wake-up push carries no content (the server never sees any). While the app is on screen it only tells the page;
// otherwise it shows a generic notification and raises the icon badge.
self.addEventListener('push', e => {
  e.waitUntil(self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then(async list => {
    const seen = list.filter(c => c.visibilityState === 'visible');
    if (seen.length) { seen.forEach(c => c.postMessage({ push: true })); return; }
    const n = await setBadge((await getBadge()) + 1);
    return self.registration.showNotification('Private Messenger', {
      body: n > 1 ? n + ' new notifications. Open the app to read them.' : 'Someone is trying to reach you. Open the app to see it.',
      tag: 'pm-wake', icon: '/icon-192.png', badge: '/icon-192.png', renotify: true, requireInteraction: false });
  }));
});
// The page tells us the real unread count whenever it changes, so the next wake-up counts on from the right number.
self.addEventListener('message', e => { const d = e.data || {}; if (d.t === 'badge') e.waitUntil(setBadge(Math.max(0, +d.n || 0))); });
self.addEventListener('notificationclick', e => {
  e.notification.close();
  const cid = e.notification.data && e.notification.data.cid;
  e.waitUntil(self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then(list => {
    const w = list.find(c => new URL(c.url).pathname === '/') || list[0];
    if (w) { w.postMessage({ cid }); return w.focus(); }
    return self.clients.openWindow('/');
  }));
});
self.addEventListener('install', e => {
  e.waitUntil(caches.open(CACHE).then(c => c.addAll(['/', '/manifest.webmanifest', '/icon.svg'])).then(() => self.skipWaiting()));
});
self.addEventListener('activate', e => {  // only retire OLD shell caches: never touch the badge counter or the app's own diagnostics markers
  e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k.startsWith('pm-shell-') && k !== CACHE).map(k => caches.delete(k)))).then(() => self.clients.claim()));
});
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url);
  if (e.request.method !== 'GET' || u.origin !== location.origin || u.pathname.startsWith('/api/') || u.pathname.startsWith('/ws')) return;
  const key = u.pathname === '/' || u.pathname.startsWith('/r/') ? '/' : e.request;
  e.respondWith(fetch(e.request).then(r => {
    if (r.ok) { const copy = r.clone(); caches.open(CACHE).then(c => c.put(key, copy)); }
    return r;
  }).catch(() => caches.match(key)));
});
"""

MANIFEST = json.dumps({
    "name": "Private Messenger", "short_name": "Messenger", "start_url": "/", "scope": "/", "display": "standalone",
    "background_color": "#0f1115", "theme_color": "#0f1115",
    "icons": [
        {"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any maskable"},
        {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any maskable"},
        {"src": "/icon.svg", "sizes": "any", "type": "image/svg+xml"},
    ],
})

ICON_SVG = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64"><rect width="64" height="64" rx="14" fill="#0f1115"/>'
            '<circle cx="32" cy="32" r="22" fill="#2dd4bf"/><path d="M20 26h24v14H30l-6 6v-6h-4z" fill="#0f1115"/></svg>')

_png_cache = {}


def icon_png(size):
    """A plain PNG icon (needed by some browsers for installability), drawn without any imaging library."""
    if size not in _png_cache:
        c, r = size / 2, size * 0.34
        bg, fg = bytes((15, 17, 21, 255)), bytes((45, 212, 191, 255))
        rows = []
        for y in range(size):
            row = bytearray([0])
            for x in range(size):
                row += fg if (x + .5 - c) ** 2 + (y + .5 - c) ** 2 <= r * r else bg
            rows.append(bytes(row))

        def chunk(tag, data):
            return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)
        _png_cache[size] = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0))
                            + chunk(b"IDAT", zlib.compress(b"".join(rows), 9)) + chunk(b"IEND", b""))
    return _png_cache[size]


# ---------------------------------------------------------------- helpers
class Push:
    """Web Push without a payload: the push service only learns 'something happened' and the service worker shows a
    generic notification. No message text, sender or any content passes through the push service."""
    def __init__(self, key_file="", contact="mailto:admin@example.com"):
        self.key = None
        if key_file and os.path.exists(key_file):
            with open(key_file, "rb") as f:
                self.key = serialization.load_pem_private_key(f.read(), None)
        if self.key is None:
            self.key = ec.generate_private_key(ec.SECP256R1())
            if key_file:
                fd = os.open(key_file, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
                with os.fdopen(fd, "wb") as f:
                    f.write(self.key.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()))
        raw = self.key.public_key().public_bytes(serialization.Encoding.X962, serialization.PublicFormat.UncompressedPoint)
        self.pub = base64.urlsafe_b64encode(raw).rstrip(b"=").decode()
        self.contact = contact

    def jwt(self, endpoint):
        u = urlparse(endpoint)
        enc = lambda b: base64.urlsafe_b64encode(b).rstrip(b"=").decode()
        head = enc(json.dumps({"typ": "JWT", "alg": "ES256"}, separators=(",", ":")).encode())
        body = enc(json.dumps({"aud": f"{u.scheme}://{u.netloc}", "exp": int(time.time()) + 12 * 3600, "sub": self.contact}, separators=(",", ":")).encode())
        r, s = decode_dss_signature(self.key.sign(f"{head}.{body}".encode(), ec.ECDSA(hashes.SHA256())))
        return f"{head}.{body}.{enc(r.to_bytes(32, 'big') + s.to_bytes(32, 'big'))}"

    def post(self, endpoint):
        """Blocking; run in a thread. Returns the HTTP status (0 on network failure)."""
        req = urllib.request.Request(endpoint, data=b"", method="POST", headers={
            "Authorization": f"vapid t={self.jwt(endpoint)}, k={self.pub}", "TTL": "3600", "Urgency": "high", "Topic": "pm-wake"})
        try:
            with urllib.request.urlopen(req, timeout=10) as r:
                return r.status
        except urllib.error.HTTPError as e:
            return e.code
        except Exception:
            return 0


def push_endpoint_ok(url):
    try:
        u = urlparse(url)
    except ValueError:
        return False
    h = (u.hostname or "").lower()
    if u.scheme != "https" or len(url) > 700 or u.username or u.password:
        return False
    if (h == "google.com" or h.endswith(".google.com")) and u.path.startswith("/fcm/"):
        return True  # Chrome's newer push endpoints (e.g. https://jmt17.google.com/fcm/send/...)
    return any(h == d or h.endswith("." + d) for d in PUSH_HOSTS)

def b64u_decode(s):
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def verify_auth(msg, nonce):
    """Return the account id if `msg` proves possession of the private key for its public key, else None."""
    try:
        raw, sig = b64u_decode(msg["pub"]), b64u_decode(msg["sig"])
        if len(raw) != 65 or raw[0] != 4 or len(sig) != 64:
            return None
        key = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), raw)
        der = encode_dss_signature(int.from_bytes(sig[:32], "big"), int.from_bytes(sig[32:], "big"))
        key.verify(der, b"pm-auth-v1|" + nonce.encode(), ec.ECDSA(hashes.SHA256()))
        return hashlib.sha256(raw).hexdigest()[:32]
    except (KeyError, TypeError, ValueError, InvalidSignature):
        return None


def detect_ip():
    """Outbound interface address; connecting a UDP socket sends no packets."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("10.255.255.255", 1))
            return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"


def private_tempdir():
    shm = "/dev/shm"
    return tempfile.mkdtemp(prefix="pm-", dir=shm if os.path.isdir(shm) and os.access(shm, os.W_OK) else None)


def make_cert(directory, ips, dns):
    """Self-signed EC P-256 certificate, written into `directory`."""
    key = ec.generate_private_key(ec.SECP256R1())
    name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "private-messenger")])
    now = datetime.datetime.now(datetime.timezone.utc)
    names = [x509.DNSName(d) for d in dns] + [x509.IPAddress(ipaddress.ip_address(i)) for i in ips]
    cert = (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(key.public_key())
            .serial_number(x509.random_serial_number())
            .not_valid_before(now - datetime.timedelta(days=1)).not_valid_after(now + datetime.timedelta(days=90))
            .add_extension(x509.SubjectAlternativeName(names), critical=False)
            .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
            .sign(key, hashes.SHA256()))
    cert_path, key_path = os.path.join(directory, "cert.pem"), os.path.join(directory, "key.pem")
    with open(cert_path, "wb") as f:
        f.write(cert.public_bytes(serialization.Encoding.PEM))
    fd = os.open(key_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(key.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()))
    return cert_path, key_path


class Flood:
    """Cheap per-connection rate limit: more than `limit` messages in `window` seconds drops the connection."""
    def __init__(self, limit=600, window=10.0):
        self.limit, self.window, self.n, self.t0 = limit, window, 0, time.monotonic()

    def hit(self):
        now = time.monotonic()
        if now - self.t0 > self.window:
            self.n, self.t0 = 0, now
        self.n += 1
        return self.n <= self.limit


# ---------------------------------------------------------------- operations: logging, crash capture, resource monitor
lg = logging.getLogger("pm")
STARTED = time.time()
SHUTDOWN = {"reason": ""}   # why the process is going away, filled in by the signal handlers
_keep = []                  # file handles that must stay open (faulthandler)


def setup_logging(log_file, debug):
    """Timestamps with date and zone, to stdout and (optionally) a size-limited rotating file. Content is never logged."""
    fmt = logging.Formatter("%(asctime)s %(levelname)-8s %(message)s", "%Y-%m-%d %H:%M:%S%z")
    handlers = [logging.StreamHandler(sys.stdout)]
    if log_file:
        handlers.append(logging.handlers.RotatingFileHandler(log_file, maxBytes=5_000_000, backupCount=5, encoding="utf-8"))
    for h in handlers:
        h.setFormatter(fmt)
    lg.handlers[:] = handlers
    lg.setLevel(logging.INFO)
    lg.propagate = False
    for name in ("uvicorn", "uvicorn.error", "uvicorn.access"):
        l = logging.getLogger(name)
        l.handlers[:] = handlers
        l.propagate = False
        l.setLevel(logging.INFO if debug else logging.WARNING)


def human(sec):
    sec = int(sec)
    d, r = divmod(sec, 86400)
    h, r = divmod(r, 3600)
    m, s_ = divmod(r, 60)
    return (f"{d}d" if d else "") + (f"{h}h" if d or h else "") + (f"{m}m" if d or h or m else "") + f"{s_}s"


CLOSE_CODES = {1000: "normal close", 1001: "going away: tab closed or page left", 1005: "closed without a status",
               1006: "connection lost without a goodbye: network drop, device asleep, browser killed or server stopping",
               1008: "policy: disconnected by the server", 1011: "server error", 1012: "server restarting", 1013: "try again later"}


def close_reason(code):
    return "server is shutting down" if SHUTDOWN["reason"] else f"client closed, code {code}: {CLOSE_CODES.get(code, 'unknown')}"


def read_kv(path, keys):
    out = {}
    try:
        with open(path) as f:
            for line in f:
                k, _, v = line.partition(":") if ":" in line else line.partition(" ")
                if k.strip() in keys:
                    out[k.strip()] = v.strip()
    except OSError:
        pass
    return out


def oom_kills():
    """How many times the kernel OOM killer fired in this cgroup (Linux cgroup v2/v1); None if unknown."""
    for path, key in (("/sys/fs/cgroup/memory.events", "oom_kill"), ("/sys/fs/cgroup/memory/memory.oom_control", "oom_kill")):
        v = read_kv(path, {key}).get(key)
        if v and v.split()[0].isdigit():
            return int(v.split()[0])
    return None


def proc_stats():
    d = {}
    st = read_kv("/proc/self/status", {"VmRSS", "VmPeak", "VmSwap", "Threads"})
    if st:
        d.update({k: v for k, v in st.items()})
        try:
            d["rss_kb"] = int(st.get("VmRSS", "0").split()[0])
        except (ValueError, IndexError):
            pass
    else:
        try:
            import resource
            d["rss_kb"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // (1 if sys.platform != "darwin" else 1024)
        except Exception:
            pass
    try:
        d["fds"] = len(os.listdir("/proc/self/fd"))
    except OSError:
        pass
    try:
        d["load"] = "/".join(f"{x:.2f}" for x in os.getloadavg())
    except (OSError, AttributeError):
        pass
    mi = read_kv("/proc/meminfo", {"MemAvailable", "MemTotal"})
    if mi:
        d["mem_avail_mb"] = int(mi.get("MemAvailable", "0 kB").split()[0]) // 1024
    try:
        with open("/sys/fs/cgroup/memory.max") as f:
            d["cgroup_limit_mb"] = (lambda v: int(v) // 1048576 if v.isdigit() else v)(f.read().strip())
        with open("/sys/fs/cgroup/memory.current") as f:
            d["cgroup_used_mb"] = int(f.read().strip()) // 1048576
    except (OSError, ValueError):
        pass
    k = oom_kills()
    if k is not None:
        d["oom_kills"] = k
    return d


def fmt_proc(d):
    return " ".join(f"{k}={v}" for k, v in d.items())


def write_state(path, **kw):
    """Small JSON file used to find out, on the NEXT start, whether this run ended cleanly."""
    try:
        tmp = path + ".tmp"
        with open(tmp, "w") as f:
            json.dump(kw, f)
        os.replace(tmp, path)
    except OSError as e:
        lg.warning(f"cannot write state file {path}: {e}")


def check_previous_run(path):
    try:
        with open(path) as f:
            old = json.load(f)
    except (OSError, ValueError):
        lg.info("no earlier run recorded (first start with this state file)")
        return
    when = lambda t: datetime.datetime.fromtimestamp(t).astimezone().strftime("%Y-%m-%d %H:%M:%S%z") if t else "?"
    if old.get("clean"):
        lg.info(f"previous run (pid {old.get('pid')}) ended CLEANLY at {when(old.get('stopped'))}: {old.get('reason', '?')}; it had run {human(old.get('stopped', 0) - old.get('started', 0))}")
        return
    last = old.get("heartbeat")
    pid = old.get("pid")
    alive = False
    if isinstance(pid, int) and pid != os.getpid():
        try:
            os.kill(pid, 0)
            alive = True
        except OSError:
            pass
    lg.error(f"PREVIOUS RUN DID NOT SHUT DOWN CLEANLY: pid {pid}, started {when(old.get('started'))}, last sign of life {when(last)} "
             f"({human(time.time() - last) if last else '?'} before this start), ran at least {human((last or 0) - old.get('started', 0))}")
    if alive:
        lg.error(f"pid {pid} is STILL RUNNING: another copy of the server is active")
    lg.error(f"its last known state: {old.get('proc')}")
    now_oom, was_oom = oom_kills(), (old.get("proc") or {}).get("oom_kills")
    if now_oom is not None and was_oom is not None and now_oom > was_oom:
        lg.error(f"=> THE LINUX OOM KILLER FIRED ({now_oom - was_oom} time(s)) since then: the server was most likely killed for using too much memory")
    else:
        lg.error("=> it left no shutdown record, so it was killed by SIGKILL (kill -9 / OOM killer / a service manager timeout), "
                 "crashed hard (segfault), or the machine lost power or rebooted. Check: dmesg -T | grep -i -E 'killed process|out of memory'; "
                 "journalctl -u <service> --since '-1 day'; uptime (was there a reboot?); and the .fatal file next to the log")


def install_crash_hooks(log_file):
    def hook(t, v, tb):
        lg.critical("UNHANDLED EXCEPTION in the main thread", exc_info=(t, v, tb))
    sys.excepthook = hook
    threading.excepthook = lambda a: lg.critical(f"UNHANDLED EXCEPTION in thread {a.thread.name if a.thread else '?'}", exc_info=(a.exc_type, a.exc_value, a.exc_traceback))
    try:  # segfaults, aborts and fatal Python errors leave a traceback here
        fh = open((log_file + ".fatal") if log_file else os.path.join(tempfile.gettempdir(), "pm-server.fatal"), "a")
        _keep.append(fh)
        faulthandler.enable(file=fh, all_threads=True)
        if hasattr(signal, "SIGUSR2"):
            faulthandler.register(signal.SIGUSR2, file=fh, all_threads=True)  # kill -USR2 <pid> dumps all stacks (hang diagnosis)
    except Exception as e:
        lg.warning(f"faulthandler not available: {e}")
    atexit.register(lambda: lg.info(f"process exiting (uptime {human(time.time() - STARTED)}, reason: {SHUTDOWN['reason'] or 'none recorded'})"))


def redact_args(argv):
    out, hide = [], False
    for a in argv:
        out.append("[hidden]" if hide else a)
        hide = a in ("--turn", "--turn-rest")
    return " ".join(out)


# ---------------------------------------------------------------- app
def build_app(ice_servers, turn_rest, verbose, tls, queue_max=0, push=None, ops=None):
    users = {}     # account id -> WebSocket     (online presence; RAM only)
    watchers = {}  # account id -> set of WebSockets that asked to be told when it goes on/offline
    watching = {}  # WebSocket -> set of account ids it watches
    rooms = {}     # room id -> {"peers": {pid: WebSocket}, "empty_since": monotonic or None, "owner": account id, "host": key, "used": bool}
    queues = {}    # recipient id -> {sender id -> [(message id, opaque encrypted blob, queued-at)]}: one queue per pair, RAM only,
                   # only if queue_max > 0; removed once delivered. When a pair's queue is full, NEW items are refused (earliest are kept).
    qtotal = [0]
    subs = {}      # account id -> web push endpoint (RAM only; lets a closed app be woken up)
    wake_last = {}  # (sender, recipient) -> monotonic time of the last wake-up

    S = collections.Counter()   # event counters since start (shown in the periodic STATS line)
    mon = {"lag": 0.0, "queue_hi": 0, "online_hi": 0}

    def log(msg, lvl=1):  # -v: connection, presence, signalling, queue and delivery events; -vv: also every ICE candidate
        if verbose >= lvl:
            lg.info(msg)

    def queue_pairs():
        return [(f, t, len(l)) for t, d in queues.items() for f, l in d.items()]

    def snapshot():
        pairs = sorted(queue_pairs(), key=lambda x: -x[2])
        qs = ", ".join(f"{f[:6]}->{t[:6]}:{n}" for f, t, n in pairs[:10]) + (" ..." if len(pairs) > 10 else "")
        keys = ("connects", "disconnects", "auth_fail", "queue_accepted", "queue_relayed_online", "queue_delivered_on_login", "queue_expired", "qack_relayed",
                "wakes_pushed", "push_failed", "signals", "undeliverable", "rooms_created", "errors", "flood_disconnects")
        tot = " ".join(f"{k}={S[k]}" for k in keys if S[k])
        pr = proc_stats()
        try:
            tasks = len(asyncio.all_tasks())
        except RuntimeError:
            tasks = "?"
        return (f"STATS up={human(time.time() - STARTED)} online={len(users)} (peak {mon['online_hi']}) rooms={len(rooms)} "
                f"queued={qtotal[0]} in {len(pairs)} pair(s) [{qs}] (peak {mon['queue_hi']}) push_subs={len(subs)} | totals: {tot or 'none yet'} | "
                f"{fmt_proc(pr)} tasks={tasks} loop_lag_max={mon['lag']:.2f}s")

    def same_origin(headers):
        origin = headers.get("origin")
        return not origin or urlparse(origin).netloc == headers.get("host")

    def security_headers(host):
        connect = "'self'"
        if host and re.fullmatch(r"[A-Za-z0-9.\-]+(:\d+)?|\[[0-9a-fA-F:]+\](:\d+)?", host):
            connect += f" {'wss' if tls else 'ws'}://{host}"
        csp = "; ".join([
            "default-src 'none'", f"script-src {SCRIPT_HASH}", f"style-src {STYLE_HASH}", f"connect-src {connect}",
            "img-src 'self' data: blob:", "media-src 'self' blob:", "manifest-src 'self'", "worker-src 'self'",
            "base-uri 'none'", "form-action 'none'", "frame-ancestors 'none'"])
        return {
            "Content-Security-Policy": csp,
            "Cross-Origin-Opener-Policy": "same-origin",
            "Cross-Origin-Resource-Policy": "same-origin",
            "X-Frame-Options": "DENY",
            "X-Content-Type-Options": "nosniff",
            "Referrer-Policy": "no-referrer",
            "Permissions-Policy": "camera=(self), microphone=(self), display-capture=(self), geolocation=(), payment=(), usb=()",
        }

    def ice_config():
        ice = list(ice_servers)
        if turn_rest:
            url, secret = turn_rest
            user = f"{int(time.time()) + TURN_CRED_TTL}:{secrets.token_hex(4)}"
            cred = base64.b64encode(hmac.new(secret.encode(), user.encode(), hashlib.sha1).digest()).decode()
            ice.append({"urls": url, "username": user, "credential": cred})
        return {"iceServers": ice, "maxPeers": MAX_PEERS, "queue": queue_max, "vapid": push.pub if push else "", "version": VERSION, "build": BUILD}

    async def send(ws, payload):
        try:
            await ws.send_text(json.dumps(payload))
            return True
        except Exception:
            return False

    async def announce(uid, online):
        for w in list(watchers.get(uid, ())):
            await send(w, {"type": "presence", "id": uid, "online": online})

    def set_watch(ws, ids):
        for i in watching.pop(ws, set()):
            s = watchers.get(i)
            if s:
                s.discard(ws)
                if not s:
                    watchers.pop(i, None)
        new = {i for i in ids if isinstance(i, str) and ID_RE.fullmatch(i)} if isinstance(ids, list) else set()
        new = set(list(new)[:MAX_WATCH])
        for i in new:
            watchers.setdefault(i, set()).add(ws)
        watching[ws] = new
        return [i for i in new if i in users]

    async def do_push(to):
        ep = subs.get(to)
        if not ep or not push:
            return None
        try:
            code = await asyncio.get_running_loop().run_in_executor(None, push.post, ep)
        except Exception as e:
            lg.warning(f"push to {to[:6]} failed: {type(e).__name__}: {e}")
            S["push_failed"] += 1
            return 0
        if code in (404, 410):  # subscription is gone
            subs.pop(to, None)
        S["wakes_pushed" if 200 <= code < 300 else "push_failed"] += 1
        log(f"wake-up push to {to[:6]} -> HTTP {code}" + (" (subscription expired, forgotten)" if code in (404, 410) else ""))
        return code

    async def reaper():
        while True:
            try:
                await asyncio.sleep(30)
                now = time.monotonic()
                for k in [k for k, t in wake_last.items() if now - t > 120]:
                    del wake_last[k]
                if queues:
                    for to in list(queues):
                        for frm in list(queues[to]):
                            keep = [it for it in queues[to][frm] if time.time() - it[2] < QUEUE_TTL]
                            gone = len(queues[to][frm]) - len(keep)
                            if gone:
                                qtotal[0] -= gone
                                S["queue_expired"] += gone
                                log(f"queue {frm[:6]} -> {to[:6]}: {gone} item(s) EXPIRED after {human(QUEUE_TTL)} undelivered")
                            if keep:
                                queues[to][frm] = keep
                            else:
                                del queues[to][frm]
                        if not queues[to]:
                            del queues[to]
                for rid, room in list(rooms.items()):
                    ttl = USED_ROOM_GRACE if room["used"] else EMPTY_ROOM_TTL
                    if not room["peers"] and room["empty_since"] is not None and now - room["empty_since"] > ttl:
                        del rooms[rid]
                        S["rooms_expired"] += 1
                        log(f"room expired ({'was used' if room['used'] else 'nobody ever joined'}); {len(rooms)} rooms left")
            except asyncio.CancelledError:
                raise
            except Exception:
                S["errors"] += 1
                lg.exception("reaper task error (continuing)")

    async def monitor():
        """Every second: detect a starved/suspended event loop. Every 30s: heartbeat into the state file. Every N seconds: a STATS line."""
        interval = ops["stats_interval"] if ops else 0
        prev, wall_prev, tick, last_stats = time.monotonic(), time.time(), 0, time.monotonic()
        while True:
            try:
                await asyncio.sleep(1)
                now, wall = time.monotonic(), time.time()
                lag = now - prev - 1
                if abs((wall - wall_prev) - (now - prev)) > 5:
                    lg.warning(f"wall clock jumped by {wall - wall_prev - (now - prev):+.0f}s (system suspended, VM paused, or time adjusted)")
                prev, wall_prev, tick = now, wall, tick + 1
                mon["lag"] = max(mon["lag"], lag)
                mon["queue_hi"] = max(mon["queue_hi"], qtotal[0])
                mon["online_hi"] = max(mon["online_hi"], len(users))
                if lag > 2:
                    lg.warning(f"event loop was blocked or starved for {lag:.1f}s (overloaded host, swapping, or the VM was paused)")
                if ops and tick % 30 == 0:
                    write_state(ops["state_path"], pid=os.getpid(), started=STARTED, heartbeat=time.time(), clean=False, online=len(users), queued=qtotal[0], proc=proc_stats())
                if interval and now - last_stats >= interval:
                    last_stats = now
                    lg.info(snapshot())
                    mon["lag"] = 0.0
            except asyncio.CancelledError:
                raise
            except Exception:
                S["errors"] += 1
                lg.exception("monitor task error (continuing)")

    def loop_exception(loop, ctx):
        S["errors"] += 1
        lg.error(f"asyncio error: {ctx.get('message')}", exc_info=ctx.get("exception"))

    @contextlib.asynccontextmanager
    async def lifespan(_app):
        asyncio.get_running_loop().set_exception_handler(loop_exception)
        tasks = [asyncio.create_task(reaper()), asyncio.create_task(monitor())]
        lg.info(f"server ready: queue={queue_max}/pair, push={'on' if push else 'off'}, TURN={'yes' if turn_rest or any('username' in i for i in ice_servers) else 'no'}, build {BUILD}")
        try:
            yield
        finally:
            for t in tasks:
                t.cancel()
            lg.info(snapshot())
            # uvicorn re-raises the stop signal after this point, so the process dies before main() could record a clean exit: do it here
            graceful = SHUTDOWN["reason"].startswith("signal")
            if ops:
                write_state(ops["state_path"], pid=os.getpid(), started=STARTED, stopped=time.time(), clean=graceful,
                            reason=SHUTDOWN["reason"] or "shut down without a signal", proc=proc_stats())
            lg.info(f"graceful shutdown complete ({SHUTDOWN['reason'] or 'no signal recorded'}); this run lasted {human(time.time() - STARTED)}")

    app = FastAPI(docs_url=None, redoc_url=None, openapi_url=None, lifespan=lifespan)
    app.pm_snapshot = snapshot

    def page_response(request):
        return HTMLResponse(PAGE, headers={**security_headers(request.headers.get("host")), "Cache-Control": "no-cache"})

    @app.get("/")
    async def index(request: Request):
        return page_response(request)

    @app.get("/r/{rid}")
    async def room_page(rid: str, request: Request):
        if not ROOM_RE.fullmatch(rid):
            return PlainTextResponse("Not found", status_code=404)
        return page_response(request)

    @app.get("/sw.js")
    async def sw():
        return Response(SERVICE_WORKER, media_type="text/javascript", headers={"Cache-Control": "no-cache", "Service-Worker-Allowed": "/"})

    @app.get("/manifest.webmanifest")
    async def manifest():
        return Response(MANIFEST, media_type="application/manifest+json", headers={"Cache-Control": "no-cache"})

    @app.get("/icon.svg")
    async def icon_svg():
        return Response(ICON_SVG, media_type="image/svg+xml", headers={"Cache-Control": "public, max-age=86400"})

    @app.get("/icon-{size}.png")
    async def icon(size: int):
        if size not in (192, 512):
            return PlainTextResponse("Not found", status_code=404)
        return Response(icon_png(size), media_type="image/png", headers={"Cache-Control": "public, max-age=86400"})

    @app.get("/api/config")
    async def config(request: Request):
        if not same_origin(request.headers) or request.headers.get("sec-fetch-site", "same-origin") not in ("same-origin", "none"):
            return JSONResponse({"error": "forbidden"}, status_code=403)
        return JSONResponse(ice_config(), headers={"Cache-Control": "no-store", "Cross-Origin-Resource-Policy": "same-origin"})

    @app.websocket("/ws")
    async def account_ws(ws: WebSocket):
        """Presence + signaling for key-holders. Identity is proven by signing a server nonce with the account key."""
        if not same_origin(ws.headers):
            await ws.close(code=1008)
            return
        await ws.accept()
        nonce, uid, flood = secrets.token_urlsafe(24), None, Flood()
        t_conn, why = time.time(), "connection ended"
        try:
            await send(ws, {"type": "challenge", "nonce": nonce})
            try:
                first = json.loads(await asyncio.wait_for(ws.receive_text(), 15))
            except (asyncio.TimeoutError, ValueError):
                first = None
            uid = verify_auth(first, nonce) if isinstance(first, dict) and first.get("type") == "auth" else None
            if uid is None:
                S["auth_fail"] += 1
                why = "auth failed"
                log("auth FAILED (no valid signature within 15s, or bad first message)")
                await send(ws, {"type": "error", "reason": "auth failed"})
                await ws.close(code=1008)
                return
            old = users.get(uid)
            users[uid] = ws
            if old is not None:
                log(f"{uid[:6]} connected again: the previous connection is replaced")
                await send(old, {"type": "replaced"})
                with contextlib.suppress(Exception):
                    await old.close(code=1000)
            S["connects"] += 1
            mon["online_hi"] = max(mon["online_hi"], len(users))
            log(f"{uid[:6]} CONNECTED ({len(users)} online), client build {str(first.get('build', 'OLD (no build number)'))[:24]}")
            await send(ws, {"type": "ready", "id": uid})
            pending = queues.pop(uid, None)
            if pending:  # delivered once, then gone from the server
                items = [{"from": f, "mid": mid, "blob": b} for f, lst in pending.items() for mid, b, _t in lst]
                qtotal[0] -= len(items)
                S["queue_delivered_on_login"] += len(items)
                log(f"{uid[:6]} reconnected: delivering {len(items)} queued item(s) from {[f[:6] + ':' + str(len(l)) for f, l in pending.items()]}; {qtotal[0]} still queued for others")
                await send(ws, {"type": "queued", "items": items})
            await announce(uid, True)
            while True:
                raw = await ws.receive_text()
                if not flood.hit():
                    S["flood_disconnects"] += 1
                    why = "disconnected by the server: too many messages (flood limit)"
                    lg.warning(f"{uid[:6]} {why}")
                    await ws.close(code=1008)
                    return
                try:
                    msg = json.loads(raw)
                except ValueError:
                    continue
                kind = msg.get("type") if isinstance(msg, dict) else None
                if kind == "watch":
                    now_on = set_watch(ws, msg.get("ids"))
                    log(f"{uid[:6]} watches {len(watching.get(ws, ()))} contacts, {len(now_on)} online: {[i[:6] for i in now_on]}")
                    await send(ws, {"type": "online", "ids": now_on})
                elif kind == "signal":
                    to, data = msg.get("to"), msg.get("data")
                    if not isinstance(to, str) or not isinstance(data, dict):
                        continue
                    target = users.get(to)
                    sk = "offer/answer" if isinstance(data.get("description"), dict) else "candidate" if "candidate" in data else "poke" if data.get("poke") else "other"
                    if sk == "offer/answer":
                        sk = str(data["description"].get("type"))
                    S["signals"] += 1
                    if target is None:
                        S["undeliverable"] += 1
                        log(f"signal {sk} {uid[:6]} -> {str(to)[:6]}: UNDELIVERABLE (recipient not online)")
                        await send(ws, {"type": "undeliverable", "to": to})
                    else:
                        ok = await send(target, {"type": "signal", "from": uid, "data": data})
                        log(f"signal {sk} {uid[:6]} -> {to[:6]}: {'relayed' if ok else 'SEND FAILED'}", 2 if sk == "candidate" else 1)
                elif kind == "queue":
                    to, blob, mid = msg.get("to"), msg.get("blob"), msg.get("mid")
                    if not isinstance(mid, str) or len(mid) > 64:
                        continue

                    async def verdict(ok, reason=""):
                        S["queue_accepted" if ok else "queue_refused_" + (reason or "x")] += 1
                        log(f"queue {uid[:6]} -> {str(to)[:6]} msg {mid[:6]}: {'accepted' if ok else 'REFUSED (' + reason + ')'}; pair holds {len(queues.get(to, {}).get(uid, [])) if isinstance(to, str) else '?'}/{queue_max}, server total {qtotal[0]} in {len(queue_pairs())} pair(s)")
                        await send(ws, {"type": "queue-ok" if ok else "queue-full", "mid": mid, "reason": reason})
                    if not isinstance(to, str) or not ID_RE.fullmatch(to) or to == uid or not isinstance(blob, str) or len(blob) > MAX_BLOB:
                        await verdict(False, "invalid")
                    elif to in users:
                        # Recipient is online but the sender could not reach them directly (e.g. NAT/firewall blocks
                        # peer-to-peer): pass the encrypted item straight through. Nothing is stored.
                        if await send(users[to], {"type": "queued", "items": [{"from": uid, "mid": mid, "blob": blob}]}):
                            S["queue_relayed_online"] += 1
                            log(f"relay {uid[:6]} -> {to[:6]} msg {mid[:6]}: handed to the ONLINE recipient (not stored)")
                            await verdict(True)
                        else:
                            await verdict(False, "offline")
                    elif queue_max <= 0:
                        await verdict(False, "disabled")
                    else:
                        lst = queues.get(to, {}).get(uid, [])
                        if any(it[0] == mid for it in lst):
                            await verdict(True)  # a retry of something already held
                        elif len(lst) >= queue_max or qtotal[0] >= MAX_QUEUED_TOTAL:
                            await verdict(False, "full")  # keep the EARLIEST messages; the sender holds the rest
                        else:
                            queues.setdefault(to, {}).setdefault(uid, []).append((mid, blob, time.time()))
                            qtotal[0] += 1
                            await verdict(True)
                elif kind == "push-sub":
                    ep = msg.get("endpoint")
                    if push and isinstance(ep, str) and push_endpoint_ok(ep) and (uid in subs or len(subs) < MAX_PUSH_SUBS):
                        subs[uid] = ep
                elif kind == "push-unsub":
                    subs.pop(uid, None)
                elif kind == "push-test":  # "does a wake-up reach this device?": push to ourselves and report what the push service said
                    if not push:
                        res = "push is switched off on this server"
                    elif uid not in subs:
                        res = "the server has no push address for this device (notification permission? service worker? a trusted HTTPS certificate is required)"
                    else:
                        code = await do_push(uid)
                        res = f"push service answered HTTP {code}" + (": accepted, the device should receive it now" if code and 200 <= code < 300 else ": NOT accepted")
                    log(f"push-test {uid[:6]}: {res}")
                    await send(ws, {"type": "push-result", "result": res})
                elif kind == "wake":  # "I just wrote to you / started a meeting": nudge a closed app to open
                    to = msg.get("to")
                    if not isinstance(to, str):
                        continue
                    log(f"wake {uid[:6]} -> {to[:6]}: {'has push' if to in subs else 'no push subscription'}, {'ONLINE' if to in users else 'offline'}", 2)
                    if push and to in subs and to not in users:
                        now_t = time.monotonic()
                        if now_t - wake_last.get((uid, to), -1e9) >= WAKE_GAP and now_t - wake_last.get(to, -1e9) >= 5:
                            wake_last[(uid, to)] = wake_last[to] = now_t
                            asyncio.create_task(do_push(to))
                elif kind == "qack":  # recipient confirms it decrypted queued messages; relayed to the sender if online, never stored
                    to, mids = msg.get("to"), msg.get("mids")
                    target = users.get(to) if isinstance(to, str) else None
                    log(f"qack {uid[:6]} -> {str(to)[:6]}: {len(mids) if isinstance(mids, list) else 0} confirmed, sender {'online' if target is not None else 'OFFLINE (not stored)'}")
                    S["qack_relayed" if target is not None else "qack_sender_offline"] += 1
                    if target is not None and isinstance(mids, list):
                        await send(target, {"type": "qack", "from": uid, "mids": [x for x in mids[:1000] if isinstance(x, str) and len(x) <= 64]})
                elif kind == "create-room":
                    mine = sum(1 for r in rooms.values() if r["owner"] == uid)
                    if len(rooms) >= MAX_ROOMS or mine >= MAX_ROOMS_PER_USER:
                        await send(ws, {"type": "error", "reason": "too many rooms"})
                        continue
                    rid = secrets.token_urlsafe(16)
                    host = secrets.token_urlsafe(16)
                    rooms[rid] = {"peers": {}, "empty_since": time.monotonic(), "owner": uid, "host": host, "used": False}
                    S["rooms_created"] += 1
                    log(f"room created by {uid[:6]} ({len(rooms)} rooms)")
                    await send(ws, {"type": "room", "id": rid, "host": host})
        except WebSocketDisconnect as e:
            why = close_reason(e.code)
        except Exception as e:
            S["errors"] += 1
            why = f"SERVER-SIDE ERROR {type(e).__name__}"
            lg.exception(f"error in the connection of {str(uid)[:6]}")
        finally:
            set_watch(ws, [])
            watching.pop(ws, None)
            if uid is not None and users.get(uid) is ws:
                del users[uid]
                S["disconnects"] += 1
                log(f"{uid[:6]} DISCONNECTED after {human(time.time() - t_conn)} ({why}); {len(users)} online")
                await announce(uid, False)
            elif uid is not None:
                log(f"{uid[:6]} old connection closed after {human(time.time() - t_conn)} (replaced by a newer one)")

    @app.websocket("/ws/room/{rid}")
    async def room_ws(ws: WebSocket, rid: str):
        """Guest meeting room signaling. No identity, no history; the link itself is the secret."""
        if not same_origin(ws.headers):
            await ws.close(code=1008)
            return
        await ws.accept()
        room = rooms.get(rid)
        if room is None:
            await send(ws, {"type": "error", "reason": "not-found"})
            await ws.close(code=1008)
            return
        peers = room["peers"]
        if len(peers) >= MAX_PEERS:
            await send(ws, {"type": "error", "reason": "full"})
            await ws.close(code=1008)
            return
        pid = secrets.token_hex(4)
        while pid in peers:
            pid = secrets.token_hex(4)
        existing = list(peers)
        peers[pid] = ws
        room["empty_since"] = None
        room["used"] = True
        is_host = False
        flood = Flood()
        t_room, why = time.time(), "connection ended"
        log(f"guest {pid} joined a room ({len(peers)} in room)")
        await send(ws, {"type": "welcome", "id": pid, "peers": existing})
        for other, w in list(peers.items()):
            if other != pid:
                await send(w, {"type": "peer-joined", "id": pid})
        try:
            while True:
                raw = await ws.receive_text()
                if not flood.hit():
                    await ws.close(code=1008)
                    return
                try:
                    msg = json.loads(raw)
                except ValueError:
                    continue
                if isinstance(msg, dict) and msg.get("type") == "host":
                    key = msg.get("key")
                    if isinstance(key, str) and hmac.compare_digest(key.encode(), room["host"].encode()):
                        is_host = True
                        await send(ws, {"type": "host-ok"})
                    continue
                if isinstance(msg, dict) and msg.get("type") == "end" and is_host:
                    rooms.pop(rid, None)  # host closes the meeting for everybody
                    for other, w in list(peers.items()):
                        await send(w, {"type": "ended"})
                        with contextlib.suppress(Exception):
                            await w.close(code=1000)
                    S["rooms_ended"] += 1
                    log("room ended by the host")
                    return
                if not isinstance(msg, dict) or msg.get("type") != "signal":
                    continue
                to, data = msg.get("to"), msg.get("data")
                target = peers.get(to) if isinstance(to, str) else None  # only peers of the SAME room are reachable
                if target is not None and isinstance(data, dict):
                    await send(target, {"type": "signal", "from": pid, "data": data})
        except WebSocketDisconnect as e:
            why = close_reason(e.code)
        except Exception as e:
            S["errors"] += 1
            why = f"SERVER-SIDE ERROR {type(e).__name__}"
            lg.exception(f"error in room connection {pid}")
        finally:
            peers.pop(pid, None)
            if not peers:
                room["empty_since"] = time.monotonic()
            log(f"guest {pid} left a room after {human(time.time() - t_room)} ({why}); {len(peers)} in room")
            for w in list(peers.values()):
                await send(w, {"type": "peer-left", "id": pid})

    @app.get("/{path:path}")
    async def not_found(path: str):
        return PlainTextResponse("Not found", status_code=404)

    return app


def main():
    ap = argparse.ArgumentParser(description="Private Messenger: zero-storage rendezvous server and web client")
    ap.add_argument("-p", "--port", type=int, default=8443, help="port to bind (default 8443)")
    ap.add_argument("--host", default="0.0.0.0", help="bind address (default 0.0.0.0)")
    ap.add_argument("-v", "--verbose", action="count", default=0, help="-v: log connection, presence, signalling and message-delivery events; -vv: also every ICE candidate relay (never message content, never IP addresses)")
    ap.add_argument("--no-tls", action="store_true", help="serve plain HTTP (only behind a reverse proxy that terminates TLS)")
    ap.add_argument("--cert", default="", help="TLS certificate (PEM); with --key, replaces the self-signed one")
    ap.add_argument("--key", default="", help="TLS private key (PEM)")
    ap.add_argument("--queue", type=int, default=0, help="offline queue: newest N encrypted messages kept in RAM per offline account until delivered (default 0 = off)")
    ap.add_argument("--log-file", default="", help="also write the log to this file (rotating, 5 MB x 5). Content and IP addresses are never logged")
    ap.add_argument("--stats-interval", type=int, default=300, help="seconds between STATS lines with online users, queues, memory, open files and event-loop lag (0 = off, default 300)")
    ap.add_argument("--state-file", default="", help="where to remember whether this run ended cleanly, to diagnose unexpected stops (default: in the temp directory)")
    ap.add_argument("--no-push", action="store_true", help="disable Web Push wake-ups for closed apps")
    ap.add_argument("--vapid-key", default="", help="file holding the push signing key (created if missing); without it a new key is made at every start and clients re-subscribe")
    ap.add_argument("--push-contact", default="mailto:admin@example.com", help="contact URI sent to push services (mailto: or https:)")
    ap.add_argument("--turn", default="", help="static TURN server as 'url,username,credential'")
    ap.add_argument("--turn-rest", default="", help="coturn use-auth-secret server as 'url,shared_secret' (per-user expiring credentials)")
    args = ap.parse_args()

    if not 1 <= args.port <= 65535:
        ap.error("port must be 1-65535")
    if not 0 <= args.queue <= 1000:
        ap.error("--queue must be 0-1000")
    if bool(args.cert) != bool(args.key):
        ap.error("--cert and --key must be given together")
    ice = [{"urls": ["stun:stun.l.google.com:19302", "stun:stun1.l.google.com:19302"]}]
    if args.turn:
        parts = args.turn.split(",", 2)
        if len(parts) != 3 or not all(parts):
            ap.error("--turn expects 'url,username,credential'")
        ice.append({"urls": parts[0], "username": parts[1], "credential": parts[2]})
    turn_rest = None
    if args.turn_rest:
        parts = args.turn_rest.split(",", 1)
        if len(parts) != 2 or not all(parts):
            ap.error("--turn-rest expects 'url,shared_secret'")
        turn_rest = (parts[0], parts[1])

    tls = not args.no_tls
    shown = detect_ip() if args.host in ("0.0.0.0", "::", "") else args.host
    url = f"{'https' if tls else 'http'}://{'[' + shown + ']' if ':' in shown else shown}:{args.port}/"
    push = None if args.no_push else Push(args.vapid_key, args.push_contact)

    setup_logging(args.log_file, args.verbose > 1)
    install_crash_hooks(args.log_file)
    state_path = args.state_file or os.path.join(tempfile.gettempdir(), f"pm-server-{args.port}.state")
    lg.info(f"=== STARTING Private Messenger server, build {BUILD}, pid {os.getpid()}, parent pid {os.getppid()} ===")
    lg.info(f"python {platform.python_version()} on {platform.platform()}; uvicorn {uvicorn.__version__}; args: {redact_args(sys.argv[1:])}")
    try:
        import resource
        lg.info(f"open-file limit {resource.getrlimit(resource.RLIMIT_NOFILE)}; user id {os.getuid()}; working dir {os.getcwd()}")
    except Exception:
        pass
    try:
        with open("/proc/uptime") as f:
            lg.info(f"machine uptime {human(float(f.read().split()[0]))}")
    except OSError:
        pass
    if os.environ.get("INVOCATION_ID") or os.environ.get("JOURNAL_STREAM"):
        lg.info("running under systemd (a service manager can stop or restart it: look for 'Stopping'/'Main process exited' in journalctl)")
    elif sys.stdin.isatty():
        lg.warning("started from an interactive terminal: closing that terminal or ssh session would normally kill the server (SIGHUP). "
                   "This server ignores SIGHUP and logs it, but a service (systemd) or tmux/screen is the dependable way to run it")
    lg.info(f"state file {state_path}; log file {args.log_file or '(none: stdout only)'}; stats every {args.stats_interval}s")
    check_previous_run(state_path)
    write_state(state_path, pid=os.getpid(), started=STARTED, heartbeat=time.time(), clean=False, proc=proc_stats())
    app = build_app(ice, turn_rest, args.verbose, tls, args.queue, push, ops={"stats_interval": args.stats_interval, "state_path": state_path})
    kwargs = dict(host=args.host, port=args.port, log_level="info" if args.verbose > 1 else "warning", log_config=None, access_log=False,
                  ws_max_size=262144, server_header=False, date_header=False)
    tmp = None
    try:
        if tls and args.cert:
            kwargs.update(ssl_certfile=args.cert, ssl_keyfile=args.key)
        elif tls:
            ips, dns = {"127.0.0.1", "::1"}, {"localhost"}
            for h in (shown, args.host):
                try:
                    ips.add(str(ipaddress.ip_address(h)))
                except ValueError:
                    if h:
                        dns.add(h)
            ips.discard("0.0.0.0")
            tmp = private_tempdir()
            cert, key = make_cert(tmp, sorted(ips), sorted(dns))
            kwargs.update(ssl_certfile=cert, ssl_keyfile=key)
        config = uvicorn.Config(app, **kwargs)
        config.load()  # reads the certificate into memory
    finally:
        if tmp:
            shutil.rmtree(tmp, ignore_errors=True)  # nothing TLS-related stays on disk

    class Server(uvicorn.Server):
        async def startup(self, sockets=None):
            await super().startup(sockets)
            if self.started:
                lg.info(f"Private Messenger online: {url}")

        def handle_exit(self, sig, frame):
            name = signal.Signals(sig).name
            who = {"SIGTERM": "asked to stop by the system or an operator (kill, systemctl stop/restart, a deploy script, container stop)",
                   "SIGINT": "Ctrl-C in the terminal"}.get(name, "see the signal name")
            SHUTDOWN["reason"] = f"signal {name}"
            lg.warning(f"received {name}: {who}. Shutting down. {app.pm_snapshot()}")
            super().handle_exit(sig, frame)

    if hasattr(signal, "SIGHUP"):
        signal.signal(signal.SIGHUP, lambda *_: lg.warning("received SIGHUP (ssh session or terminal closed?): ignored, the server keeps running"))
    if hasattr(signal, "SIGUSR1"):
        signal.signal(signal.SIGUSR1, lambda *_: lg.info("on-demand " + app.pm_snapshot()))  # kill -USR1 <pid>

    try:
        Server(config).run()
    except SystemExit as e:
        SHUTDOWN["reason"] = f"exit status {e.code}"
        lg.error(f"the server exited with status {e.code}: usually a start-up failure (port already in use, unreadable certificate); see the messages above")
        write_state(state_path, pid=os.getpid(), started=STARTED, stopped=time.time(), clean=False, reason=SHUTDOWN["reason"], proc=proc_stats())
        raise
    except BaseException as e:
        SHUTDOWN["reason"] = f"CRASH: {type(e).__name__}"
        lg.critical("THE SERVER CRASHED with an exception (traceback below). " + app.pm_snapshot(), exc_info=True)
        write_state(state_path, pid=os.getpid(), started=STARTED, heartbeat=time.time(), clean=False, crashed=repr(e), proc=proc_stats())
        raise
    SHUTDOWN["reason"] = SHUTDOWN["reason"] or "the server loop ended"
    write_state(state_path, pid=os.getpid(), started=STARTED, stopped=time.time(), clean=True, reason=SHUTDOWN["reason"], proc=proc_stats())
    lg.info(f"server stopped CLEANLY ({SHUTDOWN['reason']}) after {human(time.time() - STARTED)}")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        pass
