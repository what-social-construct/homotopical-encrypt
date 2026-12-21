module

import Protocol.Transfer.Owned.BoundedProof
meta import Protocol.Transfer.Owned.BoundedProof

public def main (args : List String) : IO Unit :=
  HomotopicalEncryption.Protocol.Transfer.Owned.BoundedProof.run args
