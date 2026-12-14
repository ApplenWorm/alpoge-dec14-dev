module

public import P.M48125
public import P.M64910
public import P.M74183
public import P.M94378

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w920300.w541013.w928397.w046107
open w357961 w357961.w080701 w883580 w883580.Field

theorem w250291 {P : ℕ} (hP : 0 < P) : ∀ (n a b : ℕ), a < P ^ n → b < P ^ n →
    (∀ i < n, a / P ^ i % P = b / P ^ i % P) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.succ_pos n)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : a / P = b / P := by
      refine w250291 hP n (a / P) (b / P) ?_ ?_ fun i hi => ?_
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at ha
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at hb
      · have := h (i + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod a P, ← Nat.div_add_mod b P, hq, h0]

theorem w997304 {P n i : ℕ} (a : ℕ) (hi : i < n) : a % P ^ n / P ^ i % P = a / P ^ i % P := by
  have e : P ^ n = P ^ i * P ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self P (by omega : n - i ≠ 0))]

variable {D : Type} [Fintype D] [DecidableEq D]

def w697364 (P r : ℕ) (x : w778835 D (P ^ r)) : Fin r → w778835 D P := fun i c => (((x c).val / P ^ (i : ℕ) : ℕ) : ZMod P)

theorem w973518 (P r : ℕ) [NeZero P] : Function.Bijective (w697364 (D := D) P r) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have : NeZero (P ^ r) := ⟨(pow_pos hP r).ne'⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => funext fun c => ZMod.val_injective _ ?_, ?_⟩
  · refine w250291 hP r _ _ (ZMod.val_lt _) (ZMod.val_lt _) fun i hi => ?_
    have := congrFun (congrFun h ⟨i, hi⟩) c
    simp only [w697364] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

theorem w488349 {P : ℕ} (hP : 0 < P) (k a b : ℕ) :
    a % P ^ k = b % P ^ k ↔ ∀ i < k, a / P ^ i % P = b / P ^ i % P := by
  constructor
  · intro h i hi
    rw [← w997304 (P := P) a hi, ← w997304 (P := P) b hi, h]
  · intro h
    refine w250291 hP k _ _ (Nat.mod_lt _ (pow_pos hP k)) (Nat.mod_lt _ (pow_pos hP k)) fun i hi => ?_
    rw [w997304 a hi, w997304 b hi]
    exact h i hi

end w920300.w541013.w928397.w046107

namespace w920300.w541013.w928397.w046107
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

def v201174 (F : E.w168529) (i : Fin F.S.r) : w131897 → w778835 E.w.D F.S.P :=
  fun ω => w697364 F.S.P F.S.r (F.X.v163401 F.S.r ω) i

theorem w344230 (F : E.w168529) (k : ℕ) (ω ω' : w131897) :
    F.X.v163401 k ω = F.X.v163401 k ω' ↔ ∀ c, (F.X.w110366 ω c).val % F.S.P ^ k = (F.X.w110366 ω' c).val % F.S.P ^ k := by
  simp only [v349236.w785909.w673210.v163401, v349236.w785909.w249855, funext_iff]
  exact forall_congr' fun c => ZMod.natCast_eq_natCast_iff' _ _ _

theorem w365518 (F : E.w168529) (i : Fin F.S.r) (ω ω' : w131897) :
    v201174 F i ω = v201174 F i ω' ↔ ∀ c, (F.X.w110366 ω c).val / F.S.P ^ (i : ℕ) % F.S.P =
      (F.X.w110366 ω' c).val / F.S.P ^ (i : ℕ) % F.S.P := by
  simp only [v201174, w697364, v349236.w785909.w673210.v163401, v349236.w785909.w249855, funext_iff, ZMod.val_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', w997304 _ i.isLt, w997304 _ i.isLt]

theorem w598176 (F : E.w168529) :
    ∃ 𝒦 : Set E.w.W.M.F, w062227 𝒦 ∧ (∀ j < F.S.r, w851296 E.w.W (F.X.v163401 (j + 1)) ∈ 𝒦) ∧
      w851296 E.w.W F.X.V ∈ 𝒦 ∧ w851296 E.w.W F.X.A ∈ 𝒦 := by
  classical
  have hP : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  let e := (Equiv.ofBijective _ (w973518 (D := E.w.D) F.S.P F.S.r)).prodCongr
    (Equiv.refl (w778835 E.w.D F.S.w211167 × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1)))))
  have w430034 : w369767 (fun ω => ((fun i => v201174 F i ω), F.X.V ω, F.X.A ω)) :=
    w063112.w523873 (v349236.w785909.v949032.w541602 F.X) e
  let Γ : Option (Option (Fin F.S.r)) → Type := fun o => match o with
    | none => w778835 E.w.D F.S.w211167
    | some none => ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1)))
    | some (some _) => w778835 E.w.D F.S.P
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (w778835 E.w.D F.S.w211167))
    | some none => inferInstanceAs (Fintype ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1))))
    | some (some _) => inferInstanceAs (Fintype (w778835 E.w.D F.S.P))
  let X : ∀ o, w131897 → Γ o := fun o => match o with
    | none => F.X.V
    | some none => F.X.A
    | some (some i) => v201174 F i
  let e2 : ((Fin F.S.r → w778835 E.w.D F.S.P) × w778835 E.w.D F.S.w211167 × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1)))) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.1
        | some none => t.2.2
        | some (some i) => t.1 i
      invFun := fun g => (fun i => g (some (some i)), g none, g (some none))
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | _ | i <;> rfl }
  have hX : w369767 (fun ω o => X o ω) := by
    have h2 := w063112.w523873 w430034 e2
    convert h2 using 1
    funext ω o
    rcases o with _ | _ | i <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := w545372.w652383 (E := E) hX
  have hV : w851296 E.w.W F.X.V ∈ 𝒦 := hmem none
  have hA : w851296 E.w.W F.X.A ∈ 𝒦 := hmem (some none)
  have hD : ∀ i, w851296 E.w.W (v201174 F i) ∈ 𝒦 := fun i => hmem (some (some i))
  have hE : w369767 (fun ω a => v201174 F a ω) :=
    ((w250976 (E := fun ω a => v201174 F a ω) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 w430034).1
  have key : ∀ j, j ≤ F.S.r → w851296 E.w.W (F.X.v163401 j) ∈ 𝒦 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : w851296 E.w.W (F.X.v163401 0) = w851296 E.w.W (fun _ : w131897 => ()) :=
        w715882 (fun ω ω' _ => (w344230 F 0 ω ω').2 fun c => by simp [pow_zero, Nat.mod_one])
          (fun _ _ _ => rfl)
      rw [e0, w246748]
      exact h.zero
    | succ j ih =>
      intro hj
      have w693883 : j < F.S.r := hj
      let w403562 : Fin F.S.r := ⟨j, w693883⟩
      have hI : w357961.w080701.Indep (F.X.v163401 j) (v201174 F w403562) := by
        refine w133732 hE (fun a : Fin F.S.r => (a : ℕ) < j) (fun ω ω' hω => ?_)
          (fun ω ω' hω => hω w403562 (lt_irrefl j))
        refine (w344230 F j ω ω').2 fun c => (w488349 hP j _ _).2 fun i hi => ?_
        exact (w365518 F ⟨i, by omega⟩ ω ω').1 (hω ⟨i, by omega⟩ hi) c
      have w188036 : w851296 E.w.W (F.X.v163401 (j + 1)) = w851296 E.w.W (v908891 (F.X.v163401 j) (v201174 F w403562)) := by
        refine w715882 (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
        · have w399353 : (F.X.v163401 j ω, v201174 F w403562 ω) = (F.X.v163401 j ω', v201174 F w403562 ω') := hω
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 w399353
          refine (w344230 F (j + 1) ω ω').2 fun c => (w488349 hP (j + 1) _ _).2 fun i hi => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact (w488349 hP j _ _).1 ((w344230 F j ω ω').1 h1 c) i hi
          · exact (w365518 F w403562 ω ω').1 h2 c
        · have hm := (w344230 F (j + 1) ω ω').1 hω
          show (F.X.v163401 j ω, v201174 F w403562 ω) = (F.X.v163401 j ω', v201174 F w403562 ω')
          refine Prod.ext ((w344230 F j ω ω').2 fun c => ?_) ((w365518 F w403562 ω ω').2 fun c => ?_)
          · exact (w488349 hP j _ _).2 fun i hi => (w488349 hP (j + 1) _ _).1 (hm c) i (by omega)
          · exact (w488349 hP (j + 1) _ _).1 (hm c) j (by omega)
      rw [w188036, (w878789 hI).1]
      exact h.box _ (ih (by omega)) _ (hD w403562)
  exact ⟨𝒦, h, fun j hj => key (j + 1) hj, hV, hA⟩

end w920300.w541013.w928397.w046107

end
