import P.M51939
import P.M04593

noncomputable section

namespace w439130.w618655.w549010

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420 MvPolynomial
open scoped Classical

abbrev Box (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem w908261 : Function.Injective (box (n := n)) := fun s t h => by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [box, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

def v185148 (a : Box n → k) : MvPolynomial (Fin 2) k := ∑ t, monomial (box t) (a t)

theorem w241109 (a : Box n → k) (t : Box n) : (v185148 a).coeff (box t) = a t := by
  simp [v185148, coeff_monomial, w908261.eq_iff]

theorem w850307 (a : Box n → k) (z : Fin 2 → K) :
    aeval z (v185148 a) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  simp [v185148, aeval_monomial, Finsupp.prod_fintype, box, Algebra.smul_def]

theorem w284890 {a : Box n → k} (h : a ≠ 0) : v185148 a ≠ 0 := fun e =>
  h (funext fun t => by rw [← w241109 a t, e]; rfl)

theorem v452872 {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : w285463.w486150 n z G) :
    v827334 (fun t : Box n => G.coeff (box t)) z := by
  have e : v185148 (fun t : Box n => G.coeff (box t)) = G := by
    ext m
    by_cases hm : ∃ t : Box n, box t = m
    · obtain ⟨t, rfl⟩ := hm
      exact w241109 _ t
    · have : G.coeff m = 0 := by
        by_contra h0
        have le (i) : m i ≤ n :=
          ((monomial_le_degreeOf i (mem_support_iff.2 h0)).trans (degreeOf_le_totalDegree _ _)).trans h.2.2.2
        exact hm (w664375 m (le 0) (le 1))
      rw [this, v185148, coeff_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [coeff_monomial, ite_eq_right fun e => hm ⟨t, e⟩]
  refine ⟨fun h0 => h.2.1 ?_, by rw [← w850307, e]; exact h.2.2.1⟩
  rw [← e, h0]
  simp [v185148]

def w405182 (X : Frame k K) {s M : ℕ} (b : Fin s → k) (L : ℕ) (ξ : Fin M → k) (Q : Fin M → w877358 k K) : Prop :=
  Set.range Q = w623496 X b L ∧ ∀ j, ξ j = (Q j).val X.x

end

theorem v738330 {α β : Type} {T : Set β} (hT : T.Countable) {r : α → β → Prop} (h : ∀ b, {a | r a b}.Countable)
    (hr : ∀ a b, r a b → b ∈ T) : {a | ∃ b, r a b}.Countable :=
  (hT.biUnion fun b _ => h b).mono fun a ⟨b, hb⟩ => Set.mem_biUnion (hr a b hb) hb

theorem v280154 {α : Type} (G : Set α) (M : ℕ) : {Q : Fin M → α | Set.range Q = G}.Countable := by
  by_cases h : G.Finite
  · refine (Set.Finite.pi' fun _ : Fin M => h).countable.mono ?_
    rintro Q rfl j
    exact ⟨j, rfl⟩
  · exact Set.countable_empty.mono fun Q hQ => h (by rw [← show Set.range Q = G from hQ]; exact Set.finite_range Q)

variable {Γ Γ' : w289150}

theorem v121055 {W W' : Γ.P → Type} {y} (h : w431947 Γ W y) (e : ∀ π, W' π → W π) :
    w431947 Γ W' fun π x j => y π x (e π j) := w431947.intro fun _ ρ j => h.v601682 ρ fun π => e _ (j π)

theorem pull {C X s b} (h : w544233 Γ C X s b) (ρ : Hom Γ' Γ) : w544233 Γ' (ρ.v539520 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.w050328, h.w715738.pull ρ⟩

theorem w258960 {P : Type} [v074912 P] {n : P → ℕ} (h : w733139 n) : w133511 fun π => Box (n π) :=
  (w133511.fin (h.add (.const 1))).v227210 (w133511.fin (h.add (.const 1)))

variable (w851052 : w013036)
include w851052

theorem w620132 (wl : w243578) {C X s b} {L M : Γ.P → ℕ} {ξ Q} (h : w544233 Γ C X s b) (hL : w733139 L) (hM : w733139 M)
    (hξ : w431947 Γ (fun π => Fin (M π)) ξ) (hQ : w960550 Γ C (fun π => Fin (M π)) Q) :
    v282432 Γ fun π x => w405182 (X π x) (b π x) (L π) (ξ π x) (Q π x) :=
  w851052.defs.and (wl.w623496 h hL hM hQ) (w851052.defs.w342952 (R := fun π x j => ξ π x j = (Q π x j).val (X π x).x) (.fin hM)
    fun _ ρ j => w851052.w780666.eq (hξ.v601682 ρ j) (w851052.pl.val (h.cur.pull ρ) (hQ.v601682 ρ j) (h.x.pull ρ)))

theorem w650036 {C} {I J : Γ.P → Type} {A Q f} (h : w628217 Γ C) (hI : w133511 I) (w513829 : w133511 J)
    (hA : w431947 Γ (fun π => I π × J π) A) (hQ : w960550 Γ C J Q) (hf : w765830 Γ C I f) :
    v282432 Γ fun π x => ∀ t : I π × J π, A π x t = (Q π x t.2).val (f π x t.1) :=
  w851052.defs.w342952 (R := fun π x (t : I π × J π) => A π x t = (Q π x t.2).val (f π x t.1)) (hI.v227210 w513829)
    fun _ ρ j => w851052.w780666.eq (hA.v601682 ρ j)
      (w851052.pl.val (h.pull ρ) (hQ.v601682 ρ fun π => (j π).2) (hf.v601682 ρ fun π => (j π).1))

theorem v879284 (wl : w243578) {P : Type} [v074912 P] {V κ : P → Type} {n : P → ℕ} (hn : w733139 n) (a : ∀ π, κ π → V π)
    (co : ∀ π, Box (n π) → κ π) (S : ∀ π, (V π → ℂ) → w523303 → Prop)
    (hS : ∀ (Γ : w289150) (ρ : Γ.P → P) (y : ∀ π, Γ.X π → V (ρ π) → ℂ) C, w733139 ρ → w431947 Γ (fun π => V (ρ π)) y →
      w628217 Γ C → v282432 Γ fun π x => S (ρ π) (y π x) (C π x))
    (hc : ∀ π C, v820467 (a π) fun y => S π y C) :
    w065599 V (fun π y => ∃ C : w523303, C.w943908 (2 * n π) ∧ v827334 (fun t => y (a π (co π t))) C.z ∧ S π y C) ∧
      ∀ π, v820467 (a π) fun y => ∃ C : w523303, C.w943908 (2 * n π) ∧ v827334 (fun t => y (a π (co π t))) C.z ∧ S π y C := by
  have d : w077656 ((w289150.v929462 P).v952775 V) fun π x C => S π x.2 C := fun Γ ρ C hC =>
    hS Γ ρ.par _ C ρ.w050328 ((w851052.defs.var (Γ := .v929462 P) V).pull ρ) hC
  refine ⟨w851052.cur.ex (Γ := (w289150.v929462 P).v952775 V)
    (R := fun π x C => v827334 (fun t => x.2 (a π (co π t))) C.z ∧ S π x.2 C) ((w733139.const 2).mul hn)
    fun Γ ρ C hC => w851052.defs.and (wl.model hC (hn.comp ρ.w050328)
      (v121055 ((w851052.defs.var (Γ := .v929462 P) V).pull ρ) fun π t => a _ (co _ t))) (d Γ ρ C hC), fun π c => ?_⟩
  by_cases h0 : (fun t => c (co π t)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := w851052.cur.list _ (w284890 h0)
  refine (Set.countable_iUnion fun i => hc π (T i) c).mono ?_
  rintro y ⟨⟨C, -, h, h'⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((w850307 _ _).trans h.2)
  exact Set.mem_iUnion.2 ⟨i, (hi _ _ d π (PUnit.unit, y)).1 h', rfl⟩

end w439130.w618655.w549010
