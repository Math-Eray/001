#!/bin/sh
set -e
# Re-check the formal proof with the pinned toolchain (requires elan: https://lean-lang.org/install/)
if [ -f proof.lean ]; then
  cp proof.lean Proof.lean
  lean Proof.lean
fi
# Rebuild the PDF
if [ -f paper.tex ]; then tectonic --untrusted paper.tex; fi
# Verify artifact hashes
shasum -a 256 -c manifest.sha256
