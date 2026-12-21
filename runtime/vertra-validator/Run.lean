module

import Protocol.Storage.PublicStack.CertifiedChain
meta import Protocol.Storage.PublicStack.CertifiedChain

public def main (args : List String) : IO Unit :=
  HomotopicalEncryption.Protocol.Storage.PublicStack.CertifiedChain.run args
