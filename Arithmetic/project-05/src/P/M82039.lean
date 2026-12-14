module
public import P.M75827
public import P.M03587
public import P.M65205
public import P.M50508
public import P.M88170
public import P.M18912
public import P.M23514
public import P.M00166
public import P.M35419
public import P.M70097
public import P.M92183
public import P.M70977
public import P.M97811
public import P.M46988
public import P.M43850
public import P.M57926
public import P.M62366
public import P.M17631
public import P.M90246
public import P.M84627
public import P.M89847
public import P.M99265
public import P.M16405
public import P.M83936
public import P.M92478
public import P.M10137
public import P.M94862
public import P.M89251
public import P.M55851
public import P.M26102
public import P.M42539
public import P.M44655
public import P.M73432
public import P.M67281
public import P.M87095
public import P.M90244
public import P.M52413
public import P.M44893
public import P.M78678
public import P.M41003
public import P.M97118
public import P.M09164
public import P.M73128
public import P.M39613
public import P.M39796
public import P.M70247
public import P.M12308
public import P.M75253
public import P.M02353
public import P.M15103
public import P.M35915
public import P.M46791
public import P.M93983
public import P.M84487
public import P.M95423
public import P.M95140
public import P.M13057
public import P.M48463
public import P.M83042
public import P.M79927
public import P.M83778
public import P.M52997
public import P.M21052
public import P.M97480
public import P.M66583
public import P.M80904
public import P.M48043
public import P.M37855
public import P.M45641
public import P.M03246
public import P.M66264
public import P.M95858
public import P.M51925
public import P.M37568
public import P.M33272
public import P.M39046
public import P.M51237
public import P.M99830
public import P.M74075
public import P.M98816
public import P.M35654
public import P.M89917
public import P.M09932

public section

namespace w387988.w206840

open NumberField w439130.V.w618655

private theorem w530634 {G : ℕ → ℕ} (hG : w767388 G) : w005269 G 2 w896125 :=
  w418701 w081524 w580038 w618758
    w258539 w479185 w899110
    w276416 w483557 w704211 w762933 hG

section w692119

variable {C : ℕ → ℕ → ℕ → ℕ → ℕ}

private theorem w245406 (hC : w300303 C) :
    (w727275 (w693005 C) ∧ w302087 (w693005 C 2)) ∧
      w378613 (w693005 C) ∧
        w792980 (w693005 C) ∧ w110936 (w693005 C 3) :=
  w393134 w521502 w932322 w566174 w717922
    w717313 w626187 w146463 hC

theorem w334789 (hC : w300303 C) : w302087 (w693005 C 2) := (w245406 hC).1.2

theorem w597133 (hC : w300303 C) : w727275 (w693005 C) := (w245406 hC).1.1

theorem w841344 (hC : w300303 C) : w378613 (w693005 C) :=
  (w245406 hC).2.1

theorem w708547 (hC : w300303 C) : w792980 (w693005 C) := (w245406 hC).2.2.1

theorem w802366 (hC : w300303 C) :
    w195117 fun r => (r + 1) * (w693005 C r + 1) :=
  w933769 ((w705422 C).1.iterate _) (w708547 hC)

theorem w762932 (hC : w300303 C) : w110936 (w693005 C 3) :=
  (w245406 hC).2.2.2

end w692119

private theorem w896866 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : Module.finrank ℚ F ≤ g) (hL : w755757 F (w128037 (w126701 (w126701 (w034933 A))) 2) g) :
    w927215 F g (w600840 A g) ∧ w509006 F g (w600840 A g) :=
  have hT := w530634 (w705422 A).w126701.w126701
  w997260 w630024 w081524 w301137
    w450918 (w959970 w210999)
    (w929255 w049813) w260113
    w050115 w994588 w406075 hT
    (w276888 w988863 w913994 w762933
      w244466 w593838 w133030 w007914
      w132131 w363827 w047469 w313472
      (w705422 A) hT) hF hL

theorem w747181 {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : w114378 F C) : w574150 F (w600840 fun e H _ n => C e H n) :=
  fun g hF => (w896866 hF (w670306 h (w714481 _ 2) g)).1

theorem w250197 {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : w114378 F C) : w807983 F (w600840 fun e H _ n => C e H n) :=
  fun g hF => (w896866 hF (w670306 h (w714481 _ 2) g)).2

theorem w180658 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w295008 A) :
    w031147 (w600840 A) :=
  fun _ _ _ _ hF => w896866 hF.1 (w508196 h (w714481 A 2) hF)

theorem w706515 {C : ℕ → ℕ → ℕ → ℕ} (h : w114378 ℚ C) :
    w738388 (w600840 fun e H _ n => C e H n) :=
  w298632 _ w326930 (w747181 h)

theorem w131355 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w295008 A) (F : Type)
    [Field F] [NumberField F] :
    w574150 F
      (w600840 fun e H _ n => A e H (Module.finrank ℚ F) n * (1 + (discr F).natAbs)) :=
  w747181 (w989097 h F)

theorem w180609 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w295008 A)
    (F : Type) [Field F] [NumberField F] :
    w807983 F
      (w600840 fun e H _ n => A e H (Module.finrank ℚ F) n * (1 + (discr F).natAbs)) :=
  w250197 (w989097 h F)

theorem w577146 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w295008 A) :
    w738388 (w600840 fun e H _ n => A e H 1 n) :=
  w706515 (w528636 h)

private theorem w616234 {G : ℕ → ℕ} (hG : w767388 G) (hR : w615954 (w128037 G 0)) :
    w005269 G 4 fun G' => w047073 G' ∧ w026869 G' :=
  w494057 w326930 w081524 w166619
    w228779 w875573 w835130
    w281928 hG hR

private theorem w900829 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w295008 A) {G : ℕ → ℕ} (hG : w767388 G)
    (hA : ∀ b, w034933 A b ≤ G b) : w005269 G 8 w257888 :=
  w294222 w630024 w326930 w081524
    w988863 w580038 w618758 w913994
    w301137 w467751 w268987 w443451
    w180091 w048536 w626609
    w451059 w857198 w248605
    w732070 w702308 w349686
    w864178 hG (w530634 hG) fun _ _ _ _ hF =>
      w508196 h (fun b => (hA b).trans (w433184 hG 2 b)) hF

theorem w561483 {K : ℕ → ℕ → ℕ → ℕ} (h : w793295 K) :
    w246719 (w975576 fun e H _ n => K e H n) ∧
      w189150 (w975576 fun e H _ n => K e H n) := by
  have hG := w705422 fun e H _ n => K e H n
  have h₁ := w616234 hG (w658997 h fun g e he =>
    (w119892 (fun e H _ n => K e H n) he le_rfl le_rfl le_rfl).trans (w433184 hG 0 g))
    12 (by norm_num)
  exact ⟨(w676793 _).1 h₁.1, (w676793 _).2 h₁.2⟩

theorem w304290 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w295008 A) :
    w314192 (w975576 A) :=
  (w448348 _).1
    (w900829 h (w705422 A) (fun _ => le_rfl) 12 (by norm_num))

theorem w042593 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w295008 A) :
    w246719 (w975576 fun e H _ n => 3 ^ A e H 1 n) ∧
      w189150 (w975576 fun e H _ n => 3 ^ A e H 1 n) :=
  w561483 (w109022 h)

theorem w369648 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ} (hA : w295008 A)
    (hK : w793295 K) :
    w740339 (w975576 fun e H d n => A e H d n + K e H n) ∧
      w448471 (w975576 fun e H d n => A e H d n + K e H n) ∧
      w713028 (w975576 fun e H d n => A e H d n + K e H n) ∧
      w652593 (w975576 fun e H d n => A e H d n + K e H n) := by
  have hG := w705422 fun e H d n => A e H d n + K e H n
  refine w942654 w875573 w489555
    w448348 w084901 w446654
    w084241 hG (w616234 hG (w658997 hK fun g e he => ?_))
    (w900829 hA hG fun b => ?_)
  · exact ((Nat.le_add_left _ _).trans (w119892 (fun e H d n => A e H d n + K e H n) he
      le_rfl le_rfl le_rfl)).trans (w433184 hG 0 g)
  · unfold w034933
    gcongr
    exact Nat.le_add_right _ _

theorem w613941 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ} (hA : w295008 A)
    (hK : w793295 K) :
    w733564 (w975576 fun e H d n => A e H d n + K e H n) := by
  have hG := w705422 fun e H d n => A e H d n + K e H n
  have hF := w616234 hG (w658997 hK fun g e he =>
    ((Nat.le_add_left _ _).trans (w119892 (fun e H d n => A e H d n + K e H n) he
      le_rfl le_rfl le_rfl)).trans (w433184 hG 0 g))
  have hC := w900829 hA hG fun b => by
    unfold w034933
    gcongr
    exact Nat.le_add_right _ _
  have h₈ := hF 8 (by norm_num)
  exact (w005269.v791119 hG 8 fun _ l => w791625 _
    (w124956 _ _ l
      (w875573 _ _ (w181423 hG (by norm_num : 7 < 8))) h₈.1 h₈.2
      (hC 8 le_rfl))) 12 (by norm_num)

theorem w244333 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : w295008 A) :
    w740339 (w975576 fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      w448471 (w975576 fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      w713028 (w975576 fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      w652593 (w975576 fun e H d n => A e H d n + 3 ^ A e H 1 n) :=
  w369648 hA (w109022 hA)

theorem w175227 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : w295008 A) :
    w733564 (w975576 fun e H d n => A e H d n + 3 ^ A e H 1 n) :=
  w613941 hA (w109022 hA)

theorem w067980 {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w109380 B C) :
    w302304 (w975576 fun e _ d _ => B e + C e d) ∧
      w719882 (w975576 fun e _ d _ => B e + C e d) ∧
      w870626 (w975576 (fun e _ d _ => B e + C e d) 1) :=
  have h₁ := w394181 w326930 w988863
    w276416 w762933 w705882 w268987
    w354757 w601596 w825265
    w156582 w984739 w712278 h
  ⟨h₁, w953784 _ h₁⟩

theorem w059093 {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable (w693005 A) ∧ Computable (w600840 A) ∧ Computable (w975576 A) :=
  have hE := w923029 A hA
  have hI := w702032
  ⟨(hI _ hE).1 5, (hI _ (hI _ (hI _ hE).2).2).1 9, (hI _ hE).1 12⟩

end w387988.w206840
