module

import Protocol.Consensus.RoundNode
meta import Protocol.Consensus.RoundNode

public def main (args : List String) : IO Unit :=
  HomotopicalEncryption.Protocol.Consensus.RoundNode.run args
