import P.M11465
import P.M99874
import P.M51600
import P.M71104

namespace w439130.w893729.Loc

open w902588

theorem w564485 (k : w032377) (l : w606030) (v : Val.v602443) : v483322 :=
  have G : w186652 := ⟨k.w482450, k.w246212, k.w290733⟩
  have K := k.loc
  have W := k.form
  have m768693 := w281130.w151482 G K (w281130.w714954 G K W)
  have st := w281130.w911523 G K
  have ta := w281130.w725191 G K W
  ⟨k, K, v349236.w100057 G K.gaussSum K.w672110 K.coord K.factor, w880667.w176544, m768693,
    w281130.w749138 G K (w281130.w516669 k.w482450) m768693, w281130.w762980, w281130.w702404,
    w281130.w645119 G K m768693 (w281130.w882138 G K (w281130.w217608 G K)),
    w281130.w008015 G K (w281130.w336822 G K m768693), w281130.w797452 G K,
    w281130.w040982 G K (w281130.w978465 G K ta (w281130.w600380 G K W st (w281130.w738730 G K ta)))
      (w281130.w232723 K.skel) (w281130.w305917 G K st (w281130.w166509 G K)),
    l.rings, l.one, l.deg, l.mul, l.w906912, l.w233169, v⟩

end w439130.w893729.Loc
