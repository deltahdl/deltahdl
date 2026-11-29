from collections.abc import Sequence
from dataclasses import dataclass, replace

CODE_REGION = 0
SKIPPED_REGION = 2
GAP_REGION = 3

Location = tuple[int, int]


@dataclass(frozen=True)
class Region:
    start: Location
    end: Location
    count: int
    kind: int


@dataclass(frozen=True)
class Segment:
    line: int
    count: int
    has_count: bool
    is_region_entry: bool
    is_gap: bool


def _sort_key(region: Region) -> tuple[Location, Location, int]:
    return region.start, (-region.end[0], -region.end[1]), region.kind


def combine_regions(regions: Sequence[Region]) -> list[Region]:
    combined: list[Region] = []
    for region in sorted(regions, key=_sort_key):
        if combined and (combined[-1].start, combined[-1].end) == (
            region.start, region.end,
        ):
            if region.kind == combined[-1].kind:
                combined[-1] = replace(
                    combined[-1], count=combined[-1].count + region.count,
                )
            continue
        combined.append(region)
    return combined


class _SegmentBuilder:
    def __init__(self) -> None:
        self.segments: list[Segment] = []
        self.active: list[Region] = []

    def start(
        self, region: Region, location: Location, entry: bool,
        skipped: bool = False,
    ) -> None:
        has_count = not skipped and region.kind != SKIPPED_REGION
        count = region.count if has_count else 0
        if self.segments and not entry and not skipped:
            last = self.segments[-1]
            if (last.has_count, last.count, last.is_region_entry) == (
                has_count, region.count, False,
            ):
                return
        self.segments.append(Segment(
            location[0], count, has_count, entry,
            has_count and region.kind == GAP_REGION,
        ))

    def _close_completed(self, until: Location | None, first: int) -> None:
        for i in range(first + 1, len(self.active)):
            region = self.active[i]
            location = self.active[i - 1].end
            if until is not None and location == until:
                break
            if location == region.end:
                continue
            for later in self.active[i + 1:]:
                if later.end == region.end:
                    region = later
            self.start(region, location, False)

    def complete_until(self, until: Location | None, first: int) -> None:
        self.active[first:] = sorted(self.active[first:], key=lambda r: r.end)
        self._close_completed(until, first)
        last = self.active[-1]
        if first and last.end != until:
            self.start(self.active[first - 1], last.end, False)
        elif not first and last.end != until:
            self.start(last, last.end, False, True)
        del self.active[first:]

    def _pop_completed(self, location: Location) -> None:
        going_on = [r for r in self.active if not r.end <= location]
        completed = [r for r in self.active if r.end <= location]
        if completed:
            self.active = going_on + completed
            self.complete_until(location, len(going_on))

    def add(self, regions: Sequence[Region], index: int) -> None:
        region = regions[index]
        self._pop_completed(region.start)
        last = index + 1 == len(regions)
        if region.start == region.end:
            skipped = last or region.kind == SKIPPED_REGION
            self.start(
                self.active[-1] if self.active else region, region.start,
                region.kind != GAP_REGION, skipped,
            )
            if skipped and self.active:
                self.start(self.active[-1], region.start, False)
            return
        if last or region.start != regions[index + 1].start:
            self.start(region, region.start, region.kind != GAP_REGION)
        self.active.append(region)


def build_segments(regions: Sequence[Region]) -> list[Segment]:
    combined = combine_regions(regions)
    builder = _SegmentBuilder()
    for index in range(len(combined)):
        builder.add(combined, index)
    if builder.active:
        builder.complete_until(None, 0)
    return builder.segments


def _starts_a_region(segment: Segment) -> bool:
    return segment.has_count and segment.is_region_entry and not segment.is_gap


def line_count(
    starting: Sequence[Segment], wrapped: Segment | None,
) -> int | None:
    starts = [s.count for s in starting if _starts_a_region(s)]
    skipped = bool(starting) and not starting[0].has_count and (
        starting[0].is_region_entry
    )
    mapped = (not skipped and (
        (wrapped is not None and wrapped.has_count) or bool(starts)
    )) or any(s.is_region_entry and s.has_count for s in starting)
    if not mapped:
        return None
    return max([wrapped.count if wrapped is not None else 0, *starts])


def line_counts(segments: Sequence[Segment]) -> dict[int, int]:
    counts: dict[int, int] = {}
    wrapped: Segment | None = None
    starting: list[Segment] = []
    index = 0
    line = segments[0].line if segments else 0
    while index < len(segments):
        if starting:
            wrapped = starting[-1]
        starting = []
        while index < len(segments) and segments[index].line == line:
            starting.append(segments[index])
            index += 1
        count = line_count(starting, wrapped)
        if count is not None:
            counts[line] = count
        line += 1
    return counts
