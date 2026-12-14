module

public import P.M91773
public import P.M31633
public import P.M52918
import P.M19577

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open v747052 v747052.Sub

namespace w431610
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : v556251) (ι : Type) [Fintype ι] : T.Sub ι := T.w857491 1 (T.o.pow ι)

theorem w619282 : low T ι ∈ T.C ι := T.w647272 1 _ v556251.w909028
theorem w671802 : low T ι ≤ T.o.pow ι := T.w181628 1 zero_le_one _ v556251.w909028
theorem w217317 : T.o ∈ T.C Unit := w972527 T.o ▸ v556251.w909028
theorem w239337 : low T ι = (T.w857491 1 T.o).pow ι := v556251.w943659 1 w217317
theorem w875723 (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [w239337, w239337]
  exact w458927 t _
theorem w489325 : low T (ι ⊕ κ) = (low T ι).w530411 (low T κ) := by
  rw [w239337, w239337, w239337, w016701]
theorem w456856 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (v556251.w366062 1 (T.w217317 ι))).2 (T.w473026 ho _)
theorem w112036 (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (v146988 t ho).trans (w458927 t _)
theorem w352853 {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.w530411 B ≤ T.o.pow (ι ⊕ κ) := (w175913 ho ho').trans (w016701 _).ge
theorem w365692 {S : T.Sub ι} (hS : S ∈ T.C ι) : T.w247121 1 S ∈ T.C ι := (T.C ι).sup_mem hS w619282
theorem w843891 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.w247121 1 S ≤ T.o.pow ι := sup_le ho w671802
theorem w373628 {S : T.Sub ι} (h : low T ι ≤ S) : T.w247121 1 S = S := sup_eq_left.2 h

structure Lift (T : v556251) (R : Type) [CommRing R] where
  M : w322504.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  w553964 : ∀ {ι} [Fintype ι] (X : M.Sub ι), w322504.w553964 X = T.v857391 (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (w837720 R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.v663963 (w837720 R t)) = (above X).v663963 t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem v509008 (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem w671802 (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem w665029 (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem w433408 : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨v556251.w909028, w431610.w671802, le_rfl⟩
  exact le_antisymm (l.w665029 ⊤) (hX ▸ l.above.monotone le_top)
theorem w535105 : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨w619282, le_rfl, w431610.w671802⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.w671802 ⊥)
theorem w819697 (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, w512847⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.v509008 X) (l.v509008 Y), le_sup_of_le_left (l.w671802 X), sup_le (l.w665029 X) (l.w665029 Y)⟩
  refine le_antisymm (w512847 ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (w512847 ▸ le_sup_left), l.above.le_iff_le.1 (w512847 ▸ le_sup_right)]
theorem w754683 (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, w512847⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.v509008 X) (l.v509008 Y), le_inf (l.w671802 X) (l.w671802 Y), inf_le_of_left_le (l.w665029 X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (w512847 ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (w512847 ▸ inf_le_left), l.above.le_iff_le.1 (w512847 ▸ inf_le_right)]
theorem w057568 (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.w530411 Y : l.M.Sub (ι ⊕ κ)) = (l.above X).w530411 (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), w996693 R f = w837720 R (w996693 ℤ f) := fun f =>
    (w973575 (Int.castRingHom R) f).symm
  rw [w747032, w754683, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← w747032,
    inf_eq_left.2 (w352853 (l.w665029 X) (l.w665029 Y))]
theorem v296260 : l.M.v296260 = 1 := by
  rw [w322504.v296260, l.w553964, w433408, v556251.w891229.2, Fintype.card_unit, Nat.cast_one]

def w340776 (l : Lift T ℤ) {N : w322504.{0} R} (B : w322504.w196431 l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  w553964 X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.w694423] using l.w553964 A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.w169061, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.v663963 (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).v663963 t ⊓ _
    rw [← B.w884161, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem w428227 : T.w857491 1 T.o ≤ T.o := T.w181628 1 zero_le_one _ w217317
theorem w731342 : T.rel T.o (T.w857491 1 T.o) ≠ ∞ := by
  simpa only [low, w972527] using w456856 (le_refl (T.o.pow Unit))

abbrev v034729 (T : v556251) : w322504.{0} ℤ := T.tow961244.v728589 T.o (T.w857491 1 T.o) w428227 w731342

def v738330 : (v034729 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (w179441.up ι).symm (w961244.lift X)) fun _ _ =>
    (w179441.up ι).symm.le_iff_le.trans w961244.v391976

theorem w190817 (X : (v034729 T).Sub ι) : w179441.up ι (v738330 X) = w961244.lift X := (w179441.up ι).apply_symm_apply _
theorem w211015 (X Y : (v034729 T).Sub ι) : v738330 (X ⊓ Y) = v738330 X ⊓ v738330 Y :=
  (congrArg (w179441.up ι).symm (w961244.v451103 X Y)).trans ((w179441.up ι).symm.map_inf _ _)
theorem w458665 (X Y : (v034729 T).Sub ι) : v738330 (X ⊔ Y) = v738330 X ⊔ v738330 Y :=
  (congrArg (w179441.up ι).symm (w961244.v496914 X Y)).trans ((w179441.up ι).symm.map_sup _ _)
theorem w762954 : v738330 (⊥ : (v034729 T).Sub ι) = low T ι :=
  (w179441.up ι).symm_apply_eq.2 <| w961244.v693254.trans <| by rw [w239337, w179441.w699019]
theorem w560611 : v738330 (⊤ : (v034729 T).Sub ι) = T.o.pow ι :=
  (w179441.up ι).symm_apply_eq.2 <| w961244.v377980.trans <| by rw [w179441.w699019]
theorem w131313 (t : Matrix κ ι ℤ) (X : (v034729 T).Sub ι) :
    v738330 (X.map t : (v034729 T).Sub κ) = (v738330 X).map t ⊔ low T κ :=
  (w179441.up κ).symm_apply_eq.2 <| (w961244.v205547 t X).trans <| by
    rw [OrderIso.map_sup, w179441.w383175, w239337, w179441.w699019, w190817]
theorem w819100 (t : Matrix κ ι ℤ) (X : (v034729 T).Sub κ) :
    v738330 (X.v663963 t : (v034729 T).Sub ι) = (v738330 X).v663963 t ⊓ T.o.pow ι :=
  (w179441.up ι).symm_apply_eq.2 <| (w961244.w659900 t X).trans <| by
    rw [OrderIso.map_inf, w179441.w642228, w179441.w699019, w190817]
theorem w950082 (X Y : (v034729 T).Sub ι) : T.rel (v738330 X) (v738330 Y) = (v034729 T).rel X Y := by
  rw [← w179441.w222933 T.tow924590, w190817, w190817]
  rfl
theorem w575774 {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (v034729 T).Sub ι, v738330 X = S :=
  ⟨w961244.v163401 w428227 w731342 (w179441.up ι S), (w179441.up ι).symm_apply_eq.2 <| (w179441.w139986 w428227 S).trans <|
    by rw [inf_eq_left.2 ho, ← w239337, sup_eq_left.2 h]⟩

private theorem w039572 {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem w078501 : w088924 (M := (v034729 T).tov747052) fun ι _ => {X | v738330 X ∈ T.C ι} where
  bot _ _ := w039572 w762954 w619282
  inf {ι} _ X Y hX hY := w039572 (w211015 X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := w039572 (w458665 X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := w039572 (w131313 t X) ((T.C κ).sup_mem (T.w944867 t _ hX) w619282)
  comap t X hX :=
    w039572 ((w819100 t X).trans (inf_comm _ _)) (T.w088030 t _ v556251.w909028 _ hX)

theorem w996884 (ι : Type) [Fintype ι] :
    w919496.v510590 (L := (v034729 T).Sub ι) {X | v738330 X ∈ T.C ι} ⊆ {X | v738330 X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.w455080 ι (T.closed (fun n => v738330 (Y n)) _ (fun n => ?_) ?_)
  · have h := T.w830435 1 _ (hY n)
    rwa [sup_eq_left.2 (w762954.ge.trans (v738330.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => w919496.w678893 X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [w950082, w950082, w322504.w903916, w322504.w903916, w919496.w640794, w919496.w189959,
      ENNReal.ofReal_add (w919496.w858848 ..) (w919496.w858848 ..)]

theorem v768555 (T : v556251) : Nonempty (Lift T ℤ) := by
  refine ⟨w322504.v376620 _ (w322504.w127237 w078501 w996884), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => v738330 (w078501.v926054.app ι X)) fun _ _ => v738330.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => w131313 t (w078501.v926054.app _ X), fun t X => w819100 t (w078501.v926054.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨w078501.v789748.le ⟨X, rfl⟩, w762954.ge.trans (v738330.monotone bot_le),
      (v738330.monotone le_top).trans w560611.le⟩
  · obtain ⟨X, rfl⟩ := w575774 h ho
    obtain ⟨Y, rfl⟩ := w078501.v789748.ge (show X ∈ {X | v738330 X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [v556251.v857391, ← low, ← w762954]
    exact congrArg ENNReal.toReal (w950082 _ _).symm

theorem Lift.w809830 (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.w433408]
  exact l.map _ ⊤

theorem w048025 (h : T.w693797) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := v768555 T
  obtain ⟨N, ⟨B⟩⟩ := w322504.w648201 l.M fun q hq => by
    have w069986 : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.w809830, h _ v556251.w909028 q hq, l.w433408, sup_eq_left.2 w671802]
    have e := w322504.w361357 (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [w069986, top_inf_eq, left_eq_add] at e
    exact (w322504.w481802 bot_le (e.trans w322504.w629957.symm).le).symm
  exact ⟨l.w340776 B⟩

theorem w209515 (P : ℕ) [hP : Fact P.Prime] (h : T.v001542 P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := v768555 T
  obtain ⟨N, ⟨B⟩⟩ := w322504.w063550 l.M P <| l.above.injective <| by
    rw [l.w809830, h _ v556251.w909028 P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.w535105, sup_idem]
  exact ⟨l.w340776 B⟩
end w431610

end w357961
