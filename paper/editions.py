"""Shared checks for the Markdown subset used in the print editions."""

import re


def table_rows(block, location, columns):
    """Validate the entire table before the renderer skips the separator."""
    rows = []
    for number, line in enumerate(block.splitlines(), 1):
        line = line.strip()
        where = f"{location}, table row {number}"
        if not (line.startswith("|") and line.endswith("|")):
            raise ValueError(f"{where}: missing outer pipe")
        cells = [cell.strip() for cell in line[1:-1].split("|")]
        if len(cells) != columns:
            raise ValueError(f"{where}: expected {columns} columns, found {len(cells)}")
        if number == 2:
            if not all(re.fullmatch(r":?-{3,}:?", cell) for cell in cells):
                raise ValueError(f"{where}: invalid separator")
        else:
            rows.append(cells)
    if len(rows) < 2:
        raise ValueError(f"{location}: expected a header, separator and data")
    return rows
