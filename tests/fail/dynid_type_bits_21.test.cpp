// EXPECT: a dynid takes 4 to 20 bits for its type
// FLAGS: -DLIBQ_DYNID_TYPE_BITS=21
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <q/dynid.hpp>
q::dynid x{"[0..100]"};
