"""Count occupied lattice sites and interior sites in two sparse examples. Standard library."""

from check_shared_difference import hull, interiors, output
from cross_sections import polygon_data


def check(dilation, above_threshold):
    small_polygon = ((0, 0), (1, 0), (2, 9))
    small_area, smaller = polygon_data(small_polygon)
    scaled = {(dilation * x, dilation * y) for x, y in small_polygon}
    larger_polygon = tuple(hull(output(scaled, {(0, 0), (2, 0), (0, 2)})))
    _, full = polygon_data(larger_polygon)
    larger = {(x, y) for x, y in full if not (3 <= x <= 7 and 0 <= y <= 3)}
    assert tuple(hull(larger)) == larger_polygon
    sums = output(larger, smaller)
    sum_polygon = tuple(hull(sums))
    sum_area, full_sum = polygon_data(sum_polygon)
    missing = (len(full - larger), len(interiors(full) - interiors(larger)))
    missing_sum = (len(full_sum - sums), len(interiors(full_sum) - interiors(sums)))
    assert all(0 < after <= before for before, after in zip(missing, missing_sum))
    larger_count = len(larger) + len(interiors(larger)) - 2
    sum_count = len(sums) + len(interiors(sums)) - 2
    cross_term = sum_count - small_area - larger_count
    assert (larger_count >= small_area ** 3) == above_threshold
    assert sum_count == sum_area - sum(missing_sum)
    assert cross_term >= 0 and cross_term ** 2 >= 4 * small_area * larger_count
    print(f"k={dilation}, t={small_area}, T={larger_count}, output triangles={sum_count}, "
          f"omitted (all, interior)={missing} -> {missing_sum}")


if __name__ == "__main__":
    check(6, False)
    check(11, True)
