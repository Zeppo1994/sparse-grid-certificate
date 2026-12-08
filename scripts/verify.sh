#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
project_dir=$PWD
lean --version
lake env true

apply_compatibility_patch() {
  local package_name=$1
  local patch_name=$2
  local package_dir=".lake/packages/$package_name"
  local patch_file="$project_dir/patches/$patch_name"

  if git -C "$package_dir" apply --reverse --check "$patch_file" 2>/dev/null; then
    return
  fi
  git -C "$package_dir" apply --check "$patch_file"
  git -C "$package_dir" apply "$patch_file"
}

apply_compatibility_patch TauCeti tauceti-4.37.0-rc2.patch
apply_compatibility_patch functionspaces functionspaces-4.37.0-rc2.patch
apply_compatibility_patch BanachProbability banach-probability-4.37.0-rc2.patch
apply_compatibility_patch HarmonicAnalysis harmonic-analysis-4.37.0-rc2.patch

lake -q exe cache get SparseGridCertificate.lean CertificateAudit.lean
lake -q --log-level=error build
lake env lean CertificateAudit.lean
