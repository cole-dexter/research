"""Plot the d=3 facet from Fig. 4 of Phys. Rev. A 106, 022415 (2022)."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main():
    # Uniform angles resolve the vertical tangents of the boundary at r = ±1.
    angle = np.linspace(0, np.pi, 1001)
    imbalance = -np.cos(angle)
    root = np.sin(angle)
    threshold = (1 + root) / (2 + root)
    separable = (1 - np.abs(imbalance)) / (3 - np.abs(imbalance))
    assert np.allclose(separable[[0, 500, -1]], [0, 1 / 3, 0])
    assert np.allclose(threshold[[0, 500, -1]], [0.5, 2 / 3, 0.5])

    fig, ax = plt.subplots(figsize=(7.4, 4.8), constrained_layout=True)
    ax.fill_between(imbalance, threshold, 1, color="#c2e5df")
    ax.fill_between(imbalance, separable, threshold, color="#e6edf9")
    ax.fill_between(imbalance, 0, separable, color="#f5f0e4")
    ax.plot(imbalance, separable, color="#827b69", linewidth=1.2)
    ax.plot(imbalance, threshold, color="#14544b", linewidth=2.5)
    ax.text(0, 0.83, "Schmidt number 3", ha="center", color="#124a43", fontsize=15)
    ax.text(0, 0.46, "Schmidt number 2", ha="center", color="#25354a", fontsize=14)
    ax.text(0, 0.13, "Separable", ha="center", color="#524a36", fontsize=14)
    ax.annotate("2/3", (0, 2 / 3), (0, -15), textcoords="offset points",
                ha="center", va="top", color="#14544b")
    ax.set(xlim=(-1, 1), ylim=(0, 1), xlabel="Population imbalance  r",
           ylabel="Population  z  of the reference Bell state")
    ax.set_xticks([-1, -0.5, 0, 0.5, 1])
    ax.set_yticks([0, 0.25, 0.5, 0.75, 1])
    for edge in ("top", "right"):
        ax.spines[edge].set_visible(False)
    ax.set_title("Entanglement dimension on the two-qutrit facet", fontsize=16, pad=13)
    out = Path(__file__).resolve().parents[2] / "papers/figures/qutrit-schmidt-boundary.png"
    fig.savefig(out, dpi=190, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    main()
