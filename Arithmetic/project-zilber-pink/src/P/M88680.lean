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
theorem w217317 : T.o ∈ T.C Unit := v556251.w972527 T.o ▸ v556251.w909028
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
    S.w530411 B ≤ T.o.pow (ι ⊕ κ) :=
  (w175913 ho ho').trans_eq (w016701 _).symm
theorem w365692 {S : T.Sub ι} (hS : S ∈ T.C ι) : T.w247121 1 S ∈ T.C ι := (T.C ι).sup_mem hS w619282
theorem w843891 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.w247121 1 S ≤ T.o.pow ι := sup_le ho w671802
theorem w373628 {S : T.Sub ι} (h : low T ι ≤ S) : T.w247121 1 S = S := sup_eq_left.2 h

omit [Fintype ι] [Fintype κ] in
private theorem w758223 (t : Matrix κ ι ℤ) : w837720 ℤ t = t := Matrix.ext fun _ _ => by simp [w837720]

omit [Fintype ι] [Fintype κ] in
private theorem w390473 {R : Type} [CommRing R] (t : Matrix κ ι ℤ) :
    (w837720 ℤ t).map (algebraMap ℤ R) = w837720 R t := Matrix.ext fun _ _ => by simp [w837720]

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
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨v556251.w909028, w431610.w671802, le_rfl⟩
  refine (l.w665029 ⊤).antisymm ?_
  rw [← e]
  exact l.above.monotone le_top
theorem w535105 : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, e⟩ := (l.range (low T ι)).2 ⟨w619282, le_rfl, w431610.w671802⟩
  refine le_antisymm ?_ (l.w671802 ⊥)
  rw [← e]
  exact l.above.monotone bot_le
theorem w819697 (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.v509008 X) (l.v509008 Y), le_sup_of_le_left (l.w671802 X),
    sup_le (l.w665029 X) (l.w665029 Y)⟩
  refine le_antisymm ?_ (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  rw [← e]
  exact l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))
theorem w754683 (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.v509008 X) (l.v509008 Y), le_inf (l.w671802 X) (l.w671802 Y),
    inf_le_of_left_le (l.w665029 X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right)) ?_
  rw [← e]
  exact l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right)))
theorem w057568 (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.w530411 Y : l.M.Sub (ι ⊕ κ)) = (l.above X).w530411 (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), w837720 R (w996693 ℤ f) = w996693 R f := fun f =>
    Matrix.ext fun _ _ => by simp only [w837720, w996693, Matrix.map_apply]; split_ifs <;> simp
  rw [w747032, ← hs, ← hs, l.w754683, l.comap, l.comap, inf_inf_inf_comm, inf_idem, w747032,
    inf_eq_left.2 (w747032 (l.above X) (l.above Y) ▸ w352853 (l.w665029 X) (l.w665029 Y))]
theorem v296260 : l.M.v296260 = 1 := by
  rw [w322504.v296260, l.w553964, l.w433408, v556251.w891229.2]
  simp

def w340776 (l : Lift T ℤ) {N : w322504.{0} R} (B : w322504.w196431 l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := ⟨fun ⟨X, e⟩ => (l.range S).1 ⟨_, e⟩, fun h => let ⟨X, e⟩ := (l.range S).2 h
    ⟨B.app _ X, by simpa using e⟩⟩
  w553964 X := by
    have e := B.w694423 _ ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply] at e
    exact e.trans (l.w553964 _)
  map t X := by
    have e := B.w169061 (w837720 ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, w390473] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.map]
  comap t X := by
    have e := B.w884161 (w837720 ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, w390473] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.comap]
end Lift

theorem w428227 : T.w857491 1 T.o ≤ T.o := T.w181628 1 zero_le_one _ w217317
theorem w731342 : T.rel T.o (T.w857491 1 T.o) ≠ ∞ := by
  have h := w456856 (T := T) (S := T.o.pow Unit) le_rfl
  rwa [w239337, v556251.w972527, v556251.w972527] at h

abbrev v034729 (T : v556251) : w322504.{0} ℤ := T.tow961244.v728589 T.o (T.w857491 1 T.o) w428227 w731342

def v738330 : (v034729 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (w179441.up ι).symm (w961244.lift X)) fun _ _ =>
    (w179441.up ι).symm.le_iff_le.trans w961244.v391976

theorem w190817 (X : (v034729 T).Sub ι) : w179441.up ι (v738330 X) = w961244.lift X :=
  (w179441.up ι).apply_symm_apply _
theorem w211015 (X Y : (v034729 T).Sub ι) : v738330 (X ⊓ Y) = v738330 X ⊓ v738330 Y :=
  (w179441.up ι).injective (by rw [OrderIso.map_inf, w190817, w190817, w190817, w961244.v451103])
theorem w458665 (X Y : (v034729 T).Sub ι) : v738330 (X ⊔ Y) = v738330 X ⊔ v738330 Y :=
  (w179441.up ι).injective (by rw [OrderIso.map_sup, w190817, w190817, w190817, w961244.v496914])
theorem w762954 : v738330 (⊥ : (v034729 T).Sub ι) = low T ι :=
  (w179441.up ι).injective (by rw [w190817, w961244.v693254, w239337, w179441.w699019])
theorem w560611 : v738330 (⊤ : (v034729 T).Sub ι) = T.o.pow ι :=
  (w179441.up ι).injective (by rw [w190817, w961244.v377980, w179441.w699019])
theorem w131313 (t : Matrix κ ι ℤ) (X : (v034729 T).Sub ι) :
    v738330 (X.map t : (v034729 T).Sub κ) = (v738330 X).map t ⊔ low T κ :=
  (w179441.up κ).injective (by
    rw [w190817, w961244.v205547, OrderIso.map_sup, w179441.w383175, w190817, w239337, w179441.w699019])
theorem w819100 (t : Matrix κ ι ℤ) (X : (v034729 T).Sub κ) :
    v738330 (X.v663963 t : (v034729 T).Sub ι) = (v738330 X).v663963 t ⊓ T.o.pow ι :=
  (w179441.up ι).injective (by
    rw [w190817, w961244.w659900, OrderIso.map_inf, w179441.w642228, w190817, w179441.w699019])
theorem w950082 (X Y : (v034729 T).Sub ι) : T.rel (v738330 X) (v738330 Y) = (v034729 T).rel X Y := by
  rw [← w179441.w222933 T.tow924590 (v738330 X) (v738330 Y), w190817, w190817]
  rfl
theorem w575774 {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (v034729 T).Sub ι, v738330 X = S := by
  refine ⟨w961244.v163401 (M := T.tow961244) w428227 w731342 (w179441.up ι S), (w179441.up ι).injective ?_⟩
  rw [w190817, w961244.w245937, inf_eq_left.2, sup_eq_left.2]
  · rw [← w179441.w699019, ← w239337]
    exact (w179441.up ι).monotone h
  · rw [← w179441.w699019]
    exact (w179441.up ι).monotone ho

theorem w078501 : w088924 (M := (v034729 T).tov747052) fun ι _ => {X | v738330 X ∈ T.C ι} where
  bot _ _ := by rw [Set.mem_ofPred_eq, w762954]; exact w619282
  inf hA hB := by rw [Set.mem_ofPred_eq, w211015]; exact (T.C _).inf_mem hA hB
  sup hA hB := by rw [Set.mem_ofPred_eq, w458665]; exact (T.C _).sup_mem hA hB
  map t _ hA := by rw [Set.mem_ofPred_eq, w131313]; exact (T.C _).sup_mem (T.w944867 t _ hA) w619282
  comap t _ hB := by
    rw [Set.mem_ofPred_eq, w819100, inf_comm]
    exact T.w088030 t _ v556251.w909028 _ hB

theorem w996884 (ι : Type) [Fintype ι] :
    w919496.v510590 (L := (v034729 T).Sub ι) {X | v738330 X ∈ T.C ι} ⊆ {X | v738330 X ∈ T.C ι} := by
  intro X hX
  choose Y hY hd using fun n : ℕ => hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine T.w455080 ι (T.closed (fun n => v738330 (Y n)) _ (fun n => ?_) ?_)
  · have hw := T.w830435 1 _ (hY n)
    rwa [sup_eq_left.2 (w762954.symm.trans_le (v738330.monotone bot_le))] at hw
  · have e : ∀ n, ENNReal.ofReal (w919496.v560712 X (Y n)) =
        T.rel (v738330 (Y n)) (v738330 X) + T.rel (v738330 X) (v738330 (Y n)) := fun n => by
      rw [w950082, w950082, w322504.w903916, w322504.w903916,
        ← ENNReal.ofReal_add (w919496.w858848 _ _) (w919496.w858848 _ _), w919496.w189959, add_comm]
    have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => w919496.w678893 X (Y n))
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    exact lim.congr e

theorem v768555 (T : v556251) : Nonempty (Lift T ℤ) := by
  let h := w078501 (T := T)
  refine ⟨{ M := w322504.v376620 _ (w322504.w127237 h w996884)
            above := OrderEmbedding.ofMapLEIff (fun X => v738330 (h.v926054.app _ X)) fun _ _ =>
              v738330.le_iff_le.trans ⟨fun l _ hx => l hx, fun l _ hx => l hx⟩
            range := fun S => ⟨?_, ?_⟩
            w553964 := fun X => ?_
            map := fun t X => ?_
            comap := fun t X => ?_ }⟩
  · rintro ⟨X, rfl⟩
    refine ⟨h.v789748.le ⟨X, rfl⟩, ?_, ?_⟩
    · rw [← w762954]
      exact v738330.monotone bot_le
    · rw [← w560611]
      exact v738330.monotone le_top
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ := w575774 hl ho
    obtain ⟨X, e⟩ := h.v789748.ge (show Y ∈ {X | v738330 X ∈ T.C _} from hS)
    exact ⟨X, congrArg v738330 e⟩
  · have e := w950082 (h.v926054.app _ X) ⊥
    rw [w762954] at e
    show ((v034729 T).rel (h.v926054.app _ X) (h.v926054.app _ ⊥)).toReal = (T.rel (v738330 (h.v926054.app _ X)) (low T _)).toReal
    rw [e, h.v926054.w696044]
  · show v738330 (h.v926054.app _ (X.map (w837720 ℤ t))) = (v738330 (h.v926054.app _ X)).map t ⊔ low T _
    rw [h.v926054.w169061, w758223, w131313]
  · show v738330 (h.v926054.app _ (X.v663963 (w837720 ℤ t))) = (v738330 (h.v926054.app _ X)).v663963 t ⊓ T.o.pow _
    rw [h.v926054.w884161, w758223, w819100]

theorem Lift.w809830 (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = w837720 ℤ (q • (1 : Matrix Unit Unit ℤ)) :=
    Matrix.ext fun i j => by
    cases i
    cases j
    simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.cast_id,
      Matrix.of_apply]
  rw [e, l.map, l.w433408]

theorem w048025 (h : T.w693797) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := v768555 T
  obtain ⟨N, ⟨B⟩⟩ := w322504.w648201 l.M fun n hn => by
    have w069986 : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit => n) = ⊤ := l.above.injective (by
      rw [l.w809830, h _ (v556251.w909028 (ι := Unit)) n hn, sup_eq_left.2 w431610.w671802, l.w433408])
    have split := w322504.w361357 (Matrix.of fun _ _ : Unit => n) (⊤ : l.M.Sub Unit)
    rw [w069986, top_inf_eq] at split
    exact (w322504.w481802 bot_le (by rw [w322504.w629957]; linarith)).symm
  exact ⟨l.w340776 B⟩

theorem w209515 (P : ℕ) [hP : Fact P.Prime] (h : T.v001542 P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := v768555 T
  have hP0 : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hP.out.ne_zero
  obtain ⟨N, ⟨B⟩⟩ := w322504.w063550 l.M P (l.above.injective (by
    rw [l.w809830, h _ (v556251.w909028 (ι := Unit)) _ hP0, padicValInt.self hP.out.one_lt, Nat.cast_one,
      l.w535105]
    exact sup_idem _))
  exact ⟨l.w340776 B⟩
end w431610

end w357961
