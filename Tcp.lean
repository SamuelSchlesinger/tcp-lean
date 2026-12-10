import Tcp.SeqNum
import Tcp.Types
import Tcp.Acceptability
import Tcp.State
import Tcp.Codec
import Tcp.Handshake
import Tcp.Teardown
import Tcp.Invariants
import Tcp.Delivery

/-- info: 'Tcp.threeWayHandshake_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tcp.threeWayHandshake_correct

/-- info: 'Tcp.simultaneousOpen_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tcp.simultaneousOpen_correct

/-- info: 'Tcp.reachable_una_le_nxt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tcp.reachable_una_le_nxt

/-- info: 'Tcp.stream_prefix_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tcp.stream_prefix_safety

/-- info: 'Tcp.Codec.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tcp.Codec.decode_encode
