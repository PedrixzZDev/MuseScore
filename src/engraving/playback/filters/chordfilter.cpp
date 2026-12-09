/*
 * SPDX-License-Identifier: GPL-3.0-only
 * MuseScore-Studio-CLA-applies
 *
 * MuseScore Studio
 * Music Composition & Notation
 *
 * Copyright (C) 2022 MuseScore Limited and others
 *
 * This program is free software: you can redistribute it and/or modify
 * it under the terms of the GNU General Public License version 3 as
 * published by the Free Software Foundation.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with this program.  If not, see <https://www.gnu.org/licenses/>.
 */

#include "chordfilter.h"

#include "dom/repeatlist.h"
#include "dom/spanner.h"
#include "dom/volta.h"

#include "internal/tremolofilter.h"

using namespace mu::engraving;
using namespace muse;

namespace {

//! Returns whether a staff-local volta permits playback of the chord's staff
//! on the current expanded repeat segment. System voltas are intentionally
//! ignored here: RepeatList already applies their structural semantics to all
//! staves while it expands the score.
bool isAllowedByStaffLocalVolta(const Chord* chord, const RenderingContext& ctx)
{
    if (!chord || !ctx.score) {
        return true;
    }

    const int expandedTick = ctx.nominalPositionStartTick + ctx.positionTickOffset;
    const RepeatList& expandedRepeats = ctx.score->expandedRepeatList();
    const auto repeatIt = expandedRepeats.findRepeatSegmentFromUTick(expandedTick);
    if (repeatIt == expandedRepeats.cend()) {
        return true;
    }

    const int pass = (*repeatIt)->playbackCount;
    if (pass <= 0) {
        return true;
    }

    const auto& spanners = ctx.score->spannerMap().findOverlapping(chord->tick().ticks(), chord->endTick().ticks());
    for (const auto& interval : spanners) {
        const Spanner* spanner = interval.value;
        if (!spanner || !spanner->isVolta() || spanner->systemFlag()) {
            continue;
        }

        const Volta* volta = toVolta(spanner);
        if (volta->staffIdx() != chord->staffIdx()) {
            continue;
        }

        // A staff-local volta is the authoritative rule for this interval.
        // Multiple overlapping local voltas are invalid notation; using the
        // first matching one keeps playback deterministic and avoids emitting
        // duplicate or dangling MIDI events.
        return volta->hasEnding(pass);
    }

    return true;
}

} // namespace

bool ChordFilter::isPlayable(const EngravingItem* item, const RenderingContext& ctx)
{
    const Chord* chord = item && item->isChord() ? toChord(item) : nullptr;
    if (!isAllowedByStaffLocalVolta(chord, ctx)) {
        return false;
    }

    return TremoloFilter::isItemPlayable(item, ctx);
}
