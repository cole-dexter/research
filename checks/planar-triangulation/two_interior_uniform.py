"""Check the finite bases and all residue classes of the saturated transfer."""

def charge(summand_size, layer_size):
    return min(summand_size, summand_size - 3 + layer_size)


def envelope(m, growth):
    return (growth * (growth - m) + 3 * m - 1) // (2 * m)


def remainder(m, growth):
    return (growth * (growth - m) + 3 * m - 1) % (2 * m)


def check_summand(m):
    budget = [0]
    for growth in range(1, 3 * m + 1):
        options = [budget[-1]]
        for size in range(1, growth + 1):
            tail = growth - charge(m, size)
            if tail >= size:
                options.append(size + budget[tail])
        budget.append(max(options))
        if budget[-1] > 0 and budget[-1] > envelope(m, growth):
            raise ArithmeticError(("budget", m, growth, budget[-1]))

    least_residue_sum = min(
        remainder(m, y + m - 1) + remainder(m, y) for y in range(m)
    )
    if least_residue_sum != m - 1:
        raise ArithmeticError(("residue", m, least_residue_sum))
    print(f"m={m}: budgets 0–{3*m} pass; minimum adjacent residue sum {least_residue_sum}")


if __name__ == "__main__":
    for summand_size in range(5, 11):
        check_summand(summand_size)
