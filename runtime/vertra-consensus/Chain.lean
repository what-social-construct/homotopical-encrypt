module

import Protocol.Storage.PublicStack.RoundChain
meta import Protocol.Storage.PublicStack.RoundChain

public def main (args : List String) : IO Unit :=
  HomotopicalEncryption.Protocol.Storage.PublicStack.RoundChain.run args
