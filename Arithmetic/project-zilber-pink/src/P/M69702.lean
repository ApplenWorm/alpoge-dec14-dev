module
public import P.M58465
public import P.M16175
public import P.M19582
public import P.M71008

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ}

theorem w504630 (m : ℕ) (l : Fin 7) : w949607 (m + 1) l ≤ m + 1 := by unfold w949607; split_ifs <;> omega

theorem w876705 {z : w560388.w300491 (ZMod (p ^ (m + 1)))} {z' : w560388.w300491 ℤ} {ω : Fin 7 →
    ℝ} {θ : ℝ}
    (h : ∀ l, ω l ≠ 0 → z l = (z' l : ZMod (p ^ (m + 1)))) :
    w084218 (w949607 (m + 1)) K (w128737 p K z) ω θ = w084218 (w949607 (m + 1)) K (w664217 p K z') ω θ := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine w958461 fun l hl => w049429 ?_
  have e : ((z l).val : ℤ) ≡ z' l [ZMOD (p : ℤ) ^ (m + 1)] := by
    rw [h l hl, ZMod.val_intCast]
    exact_mod_cast Int.mod_modEq _ _
  exact e.of_dvd (pow_dvd_pow _ (w504630 m l))

variable (p K m N) in
def w723365 : w667447 (w560388.w300491 ℤ) → Submodule K (w461399 p (w949607 (m + 1)) K N)
  | .t z T θ => w181772 p _ K N (w084218 _ K (w664217 p K z) (w502878 T) (θ * N))
  | .c ω γ => w181772 p _ K N (w240864 p _ K (fun l => (ω l : ℝ)) (γ * N))

theorem w904909 (x : w689164 (w667447 (w560388.w300491 ℤ))) :
    (up (ZMod (p ^ (m + 1))) x).eval (w124998 p K (m + 1) N) = x.eval (w723365 p K m N) := by
  rw [up, w689164.map, w689164.w979088]
  congr 1
  funext a
  cases a with
  | t z T θ =>
    simp only [w689164.eval.eq_1, w667447.map, w124998, w723365]
    exact congrArg (w181772 p _ K N) (w876705 (K := K) fun _ _ => rfl)
  | c ω γ => rfl

theorem w224183 {α : Type} {f : α → Submodule K (w461399 p (w949607 (m +
    1)) K N)} {x₀ : w689164 α} {L : List (w689164 α)}
    {Q : v129527 K (w949607 (m + 1))} : Q ∈ w749805 p _ K N ((w689164.v350108 x₀ L).eval f) ↔
      Q ∈ w749805 p _ K N (x₀.eval f) ∧ ∀ x ∈ L, Q ∈ w749805 p _ K N (x.eval f) := by
  induction L with
  | nil => simp [w689164.v350108]
  | cons x L ih =>
    rw [show w689164.v350108 x₀ (x :: L) = x.sup (w689164.v350108 x₀ L) from rfl, w689164.eval.eq_2, w125098,
        Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

theorem w502497 {V : Type} [AddCommGroup V] [Module K V] {A B : Submodule K V} (h : A ≤
    B) : w850890 A B = 0 := by
  rw [w850890, sup_eq_right.2 h, sub_self]

theorem w014659 (T : Finset (Fin 7)) (l : Fin 7) : 0 ≤ w502878 T l :=
    by unfold w502878; split_ifs <;> norm_num

theorem w770248 {y : w300491 p (Fin 7) K} {ω ω' : Fin 7 → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    w084218 (w949607 (m + 1)) K y ω θ ≤ w084218 (w949607 (m + 1)) K y ω' θ := by
  intro Q hQ
  rw [w162881] at hQ ⊢
  exact fun I hI => hQ I ((w946431 h I).trans hI)

theorem w308194 {T T' : Finset (Fin 7)} (h : T ⊆ T') (l : Fin 7) : w502878 T l ≤ w502878 T' l := by
  unfold w502878
  by_cases hl : l ∈ T
  · simp [hl, h hl]
  · simp only [hl, ↓reduceIte]; split_ifs <;> norm_num

theorem w977234 {z z' : w560388.w300491 (ZMod (p ^ (m +
    1)))} {T : Finset (Fin 7)} {θ : ℝ} (h : ∀ l ∈ T, z l = z' l) :
    w084218 (w949607 (m + 1)) K (w128737 p K z) (w502878 T) θ = w084218 (w949607 (m +
        1)) K (w128737 p K z') (w502878 T) θ := by
  refine w958461 fun l hl => ?_
  have hT : l ∈ T := by_contra fun hn => hl (by simp [w502878, hn])
  simp only [w128737, w664217, h l hT]

theorem w004982 : (fun l => (w016332.w649723 l : ℝ)) = w502878 {4, 5, 6} := by
  funext l; fin_cases l <;> simp [w016332.w649723, w502878]

private theorem w552688 {A B : Submodule K (v129527 K (w949607 (m + 1)))} (h : A ≤ B) :
    w181772 p _ K N B ≤ w181772 p _ K N A :=
  Submodule.dualAnnihilator_anti (Submodule.comap_mono h)

theorem w275185 {z z' : w560388.w300491 (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, z l = z' l) : w124998 p K (m + 1) N (.t z T' θ) ≤ w124998 p K (m + 1) N (.t z' T θ) := by
  refine w552688 ?_
  rw [← w977234 h]
  exact w770248 (w308194 hT)

theorem w257755 {z z' : w560388.w300491 (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ θ' : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) :
    w124998 p K (m + 1) N (.t z T' θ') ≤ w124998 p K (m + 1) N (.t z' T (θ' + θ)) ⊔ w124998 p K (m +
            1) N (.c w016332.w649723 θ) := by
  set S := T.filter fun l : Fin 7 => (l : ℕ) < 4
  have hS : ∀ l ∈ S, z' l = z l := fun l hl => ((Finset.mem_filter.1 hl).elim (h l)).symm
  have hw : ∀ l, w502878 T l ≤ w502878 S l + (w016332.w649723 l : ℝ) := by
    intro l
    rw [congrFun w004982 l]
    unfold w502878
    split_ifs with h1 h2 h3 <;> try norm_num
    exact h2 (Finset.mem_filter.2 ⟨h1, by fin_cases l <;> simp_all⟩)
  rw [w742792]
  simp only [w124998, w125098, w073237]
  rintro Q ⟨⟨h1, hO⟩, h2, -⟩
  refine ⟨?_, hO⟩
  rw [add_mul] at h1
  have h3 := w844465 (fun l => NNReal.coe_nonneg _) hw h1 h2
  rw [w977234 hS] at h3
  exact w770248 (w308194 ((Finset.filter_subset _ _).trans hT)) h3

theorem w104246 {d B : ℕ} {ω : Fin d → ℤ} (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ B) : ω ∈ w623496 d B := by
  simp only [w623496, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨fun i => ⟨(ω i).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
  simp [Int.toNat_of_nonneg (h i).1]

private theorem w038745 {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (e : ℕ) (z : Fin 3 → A)
    (l : Fin 7) : f (sig v e z l) = sig v e (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [sig]

private theorem w464371 {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (z : Fin 2 → A)
    (l : Fin 7) : f (w660062 v z l) = w660062 v (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [w660062]

theorem w839730 (v : Fin 3) (e : ℕ) (ω : Fin 3 → ℤ) :
    (fun l => eval ω (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l)) = sig v e ω := by
  funext l
  rw [w038745 (eval ω)]
  simp

theorem w004837 (v : Fin 3) (ω : Fin 2 → ℤ) :
    (fun l => eval ω (w660062 v (X : Fin 2 → MvPolynomial (Fin 2) ℤ) l)) = w660062 v ω := by
  funext l
  rw [w464371 (eval ω)]
  simp

theorem w789754 (v : Fin 3) (e : ℕ) (l : Fin 7) :
    (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l).totalDegree ≤ e + 1 := by
  have hm : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2).totalDegree ≤ e + 1 :=
    (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans (by simp)) (by simp))
  have hs : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2 - X 0).totalDegree ≤ e + 1 :=
    (totalDegree_sub _ _).trans (max_le hm (by simp))
  fin_cases v <;> fin_cases l <;> simp [sig] <;> first | exact hm | exact hs

theorem w892236 (v : Fin 3) (l : Fin 7) : (w660062 v (X : Fin 2 →
    MvPolynomial (Fin 2) ℤ) l).totalDegree ≤ 1 := by
  fin_cases v <;> fin_cases l <;> simp [w660062]
  exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))

theorem w249013 {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → ℤ) (l : Fin 7) :
    sig v e (fun i => (z i : A)) l = (sig v e z l : ℤ) := by
  simpa using (w038745 (Int.castRingHom A) v e z l).symm

theorem w604361 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → ℤ) (l : Fin 7) :
    w660062 v (fun i => (z i : A)) l = (w660062 v z l : ℤ) := by
  simpa using (w464371 (Int.castRingHom A) v z l).symm

theorem w266348 : w722469 p (w949607 (m + 1)) K N ≤ w271546 p _ K 1 N :=
  fun _ hQ => w606670.2 fun a ha => (w516864.1 hQ a ha).le

theorem w070121 (a b : ℝ) (x : v174850 (w158898 2 (m + 1))) :
    v957260 p ![a, b] x = a * v957260 p (w502878 {0}) x + b * v957260 p (w502878 {1}) x := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [w502878] <;> ring

theorem w585968 : w664217 p K (0 : Fin 7 → ℤ) = 0 := by
  funext l
  simp [w664217]

end w357961.w560388.w846893
