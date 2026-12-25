# Images made by point-mass lenses at several distances

**Status, December 25, 2026: published as a preprint on alphaXiv and archived on Zenodo. Not posted to arXiv and not peer reviewed.**

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.multiplane-point-mass-lens-image-countsv1) · [DOI (v1)](https://doi.org/10.5281/zenodo.25617348) (PDF and data package; CC BY 4.0)

[Paper (PDF, with supplement)](paper/lens_images.pdf) · [arXiv source](paper/lens_images_arxiv_source.tar.gz) · [Text](paper/manuscript.md) · [Supplement](paper/supplement.md) · [Data package](data_package/README.md) ([zip](lens_images_data.zip))

**Eighteen images from three point masses at three distances, and other exact counts and bounds for multiplane lenses**
Cole Dexter, independent researcher, [cole@co-dex.io](mailto:cole@co-dex.io)

Point masses at different distances can split one point source into many images. The paper asks how many are possible. Write $N(g_1,\dots,g_K)$ for the largest number of nondegenerate images with $g_k$ masses in plane $k$.

| Masses per plane | Known before | Here | Upper bound |
| --- | --- | --- | --- |
| (1,2), (2,1) | 12 | **14, exact** | 14 |
| (1,1,1) | 14 | **18, exact** | 18 |
| (1,3), (3,1) | 24 | at least 24, as a case of the next row | 26 |
| (1,g), (g,1), every g from 2 | 10g − 10; 12 for g = 2, 24 for g = 3 | **at least 10g − 6** | 2(g² + g + 1) |
| (1,1,1,1) | 36 | at least 38 | 54 |

## Credit to earlier work

- The upper bounds are due to an [anonymous preprint](https://doi.org/10.5281/zenodo.23075650) and to [An](https://arxiv.org/abs/2610.25594). The paper proves the cases it needs again.
- [Besevic](https://doi.org/10.5281/zenodo.24695982) already had a (3,1) lens with 24 images, and the composition theorem with a formal proof. [Vats](https://doi.org/10.5281/zenodo.24862418) also proved composition and had the 14-image lens for (1,1,1).
- Placing a light mass at an image without shear to make six images is known for a single plane: [Rhie](https://arxiv.org/abs/astro-ph/0305166) and [Sète, Luce and Liesen](https://arxiv.org/abs/1405.2785). The new part is the use of a different plane and the proof for every g.

The searches for earlier work were made on December 24, 2026. The subject is moving quickly, and an unindexed result may exist.

## Check the results

Python 3.10 or later:

```sh
pip install python-flint numpy mpmath sympy scipy
cd physics/multiplane-lens-images/data_package/code
python verify.py    # at least n images for each of the 13 lenses
python count.py     # exactly n for the lenses with 14, 18, 24 and 34 images
```

The programs prove the counts for the listed lenses. The bound 10g − 6 for every g rests on a written proof (Section 6 and Supplement S5), which has no formal verification.

## Open

Whether 26 images are possible for (1,3); 25 is excluded because the number is even. For larger g, everything between 10g − 6 and 2(g² + g + 1).

## Use of AI

The analysis, programs, proofs and text were produced with AI tools (Anthropic's Claude), and all checks were made by AI tools. No human expert has reviewed the work. The manuscript is a sole-author submission edition with this disclosure.

## Licence

© 2026 Cole Dexter. The paper, its supplement and the [data package](data_package/README.md) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
