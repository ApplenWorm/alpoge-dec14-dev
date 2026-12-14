module
public import P.M60932
public import P.M47472
public import P.M31315
public import P.M30341
public import P.M19188
public import P.M64539
public import P.M91529
public import P.M11067
public import P.M40029
public import P.M32464
public import P.M25610
public import P.M66116
public import P.M11077
public import P.M92934
public import P.M00211
public import P.M63705
public import P.M93756
public import P.M01098
public import P.M92759
public import P.M58882
public import P.M68959
public import P.M84708
public import P.M10842
public import P.M29149
public import P.M37782
public import P.M83794
public import P.M50283
public import P.M34251
public import P.M22507
public import P.M23158
public import P.M10766
public import P.M32348
public import P.M62827
public import P.M64731
public import P.M26963
public import P.M88308
public import P.M93303
public import P.M96312
public import P.M00339
public import P.M85211
public import P.M25149
public import P.M55311
public import P.M06804
public import P.M75600
public import P.M75571
public import P.M43845
public import P.M71618
public import P.M38379
public import P.M02630
public import P.M44807
public import P.M86542

@[expose] public section

noncomputable section
namespace w439130.w979832.v353820
open w439130.w979832.w483981 w439130.w979832.w552837 w439130.w979832.w041480

theorem w108001 (C : ℝ → ℝ) (hP : w330378 C) :
    w783953 fun ε => 3 + 3 * C ε * 4 ^ ε :=
  w487223 w093992 (v276792 w847524 w093992) cases (w071635 w847524 v491954 w176494)
    (w312967 w847524 v491954 w176494 w093992) (w362803 w847524 v491954 w176494) C hP

theorem w033574 (C : ℝ → ℝ) (hP : w330378 C) :
    w521143 fun ε => 3 + 3 * C ε * 4 ^ ε :=
  w971489 w385511 w652833 w913240 _ (w830847 _ (w108001 C hP))
    (w108001 C hP)

theorem w357484 (K : ℕ → ℕ) (hK : w718848 K) :
    w015646 fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  w259966 _ (w108001 _ (w425035 K hK))

theorem w784198 (G G' : ℕ → ℕ) (lift : w439130.V.w618655.Lift G G') (fibre : w387988.w233111.w054166 G)
    (w482450 : w439130.w979832.v174840.w798334 G) : w439130.w979832.w993584.w652078 G' :=
  w439130.w979832.w993584.w907602 w439130.w979832.Pair.w159009 w439130.w979832.w993584.w954455
    w439130.w979832.w993584.w818303 w439130.w979832.w993584.w213807
    (w439130.w979832.v174840.w505497 w439130.w979832.v249888.w627174) w439130.w979832.w993584.w517798
    w439130.w979832.w993584.w417139 w439130.w979832.w993584.w861249
    (w439130.w979832.w993584.w014394 w439130.w979832.v174840.w639114 w439130.w979832.v174840.w067935
      w439130.w979832.v174840.w961295)
    w439130.w979832.w993584.w695561 w439130.w979832.w993584.w880130 w439130.w979832.w993584.w621916 G G' lift fibre w482450

theorem w209879 (K G' : ℕ → ℕ) (hP : w439130.w979832.w424628.w231557 K)
    (lift : w439130.V.w618655.Lift (fun n => 8 * w439130.w979832.w124985 n * K (2 * n + 1)) G') :
    w439130.w979832.w424628.w957290 G' :=
  w439130.w979832.w424628.w420946
    (w439130.w979832.w424628.w495613 w439130.w979832.w424628.w677948 w439130.w979832.w424628.w102606
      w439130.w979832.w424628.w231273 w439130.w979832.w424628.w999235 w439130.w979832.w424628.w502611)
    w439130.w979832.w424628.w170447 w439130.w979832.w424628.w071750 w439130.w979832.w424628.w484953 _ G' lift
    (w439130.w979832.w424628.w841030 w439130.w979832.w159009 w439130.w979832.w424628.w817967 K hP)

theorem w105822 : w439130.w979832.w952568.w403621 :=
  w439130.w979832.w952568.w650008 w439130.w979832.w952568.w145316
    w439130.w979832.w952568.w865035 w439130.w979832.w952568.w255017

end w439130.w979832.v353820
