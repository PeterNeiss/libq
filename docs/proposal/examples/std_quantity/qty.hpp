// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once

// The quantity paper's listings run on a fork of mp-units, whose quantity takes a libq number
// (https://github.com/PeterNeiss/mp-units, branch libq). quantity is the fork's, qty is q::id.

#include <mp-units/core.h>
#include <mp-units/integrations/libq.h>
#include <mp-units/systems/isq.h>
#include <mp-units/systems/si.h>
#include <mp-units/systems/usc.h>

#include <q/id.hpp>

template <q::key K>
using qty = q::id<K>;

using namespace mp_units;
using namespace mp_units::si::unit_symbols;
using namespace q::literals;
