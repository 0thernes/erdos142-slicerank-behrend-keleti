# Slice rank of cyclic tensors and progression-free constructions

## How to cite this software

The latest archival tag reviewed here is [v1.0.1](https://github.com/0thernes/erdos142-slicerank-behrend-keleti/releases/tag/v1.0.1) from 2026-12-16 UTC. Its Git commit is [7139d8d236585b6cef01bcbb76200bdb14859771](https://github.com/0thernes/erdos142-slicerank-behrend-keleti/tree/7139d8d236585b6cef01bcbb76200bdb14859771). The citation refers to that edition. For subsequent changes record the actual commit as well. The working tree contains unreleased corrections. No published tag or DOI was replaced.

The [previous main revision](https://github.com/0thernes/erdos142-slicerank-behrend-keleti/tree/ed1ae8deae16b3054e0ca28190fc119d3e99eff6) carried version 1.0.0 in VERSION, 1.0.0 in the citation, 1.0.0 in the Lake package and 1.0.1 in the Zenodo template. The version fields here follow the GitHub release label. This convention does not change older ZIP contents. A future release requires a new version, date and matching source reference.

The former template linked [a Software Heritage snapshot](https://archive.softwareheritage.org/swh:1:snp:5a67cfa16e641daaaf22d33c6aed0af0dc648115). A snapshot records repository references at a point in time. Check its branch or tag target against the desired revision before citing it. It cannot serve as a permanent identity for every future release. The timestamp response and older verification receipt apply only to their original inputs. No current timestamp or new independent kernel attestation is claimed.

## Mathematical scope

The tensor and construction results apply to their stated algebraic objects. A full slice rank statement alone supplies no improvement to the extremal interval bounds. This AI-assisted research software accompanies an unrefereed study. The original paper and supplementary material are retained as historical documents. Earlier priority descriptions and declaration names carry no additional proof content. The software supplies no resolution of Erdős problem 142.

The [core report list](SliceRankBehrendChasm/VerifyAxioms.lean) names 10 declarations. The [comparator](lean/Solution.lean) supplies the following 2 targets.

- `Challenge.universal_cyclic_full_slice_rank`
- `Challenge.behrend_keleti_and_spectral_flip`

The live check rejects missing, extra, repeated or reordered reports, unexpected output and dependencies outside propext, Classical.choice and Quot.sound. Statement templates can contain deliberate proof placeholders. They are excluded from the solution checks. These checks test declared dependencies. They do not establish external comparator acceptance, novelty, or the validity of hypotheses beyond the formal statements.

## Rebuild

Use Git, Python 3.11 or later and the [Lean toolchain](lean-toolchain). Start in a clean LF checkout. The checksum check compares the entire Git inventory against CHECKSUMS.sha256 and excludes only the manifest itself. A checksum establishes byte agreement only if the reference is trusted.

~~~sh
git rev-parse HEAD
python3 -B -O scripts/check_evidence.py
lake build
lake env lean -DwarningAsError=true SliceRankBehrendChasm/VerifyAxioms.lean
lake env lean -DwarningAsError=true lean/Solution.lean
python3 -B -O scripts/check_evidence.py --lean
lake env leanchecker --fresh SliceRankBehrendChasm
~~~

See the [workflow](.github/workflows/verify.yml) for additional project-specific commands. The local checker also accepts a proposed tag via --tag. Before tagging a new version, review the citation revision and date independently.
