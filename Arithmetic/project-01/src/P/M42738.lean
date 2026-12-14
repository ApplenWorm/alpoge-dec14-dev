import P.M41489
import P.M87227
import P.M30739
import P.M01897
set_option autoImplicit false

namespace w858682.w688618
end w858682.w688618
namespace w438756.w688618
open w858682 w858682.w688618
variable [v139598]
open MvPolynomial w438756.M w456828
open w456828.C (w676138 w108942 w386578 v921748)
open w456828.C.w193593 (v132842 w309973)
open Fintype (card)
attribute [local irreducible] w456828.w731930
variable {α γ τ τ' : Type} {B a j k κ : ℕ} {p q : C.w387038 α τ}

theorem w934739 {Ω : Type} [Field Ω] (x : τ → Ω) (P : MvPolynomial τ Ω) : bind₁ (fun t => (C (x t) : MvPolynomial Empty Ω)) P = C (eval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
theorem w833574 (h : v921748 a p) (w : τ → α) : w108942 (a * (1 + 2)) fun Ω _ c => eval (c ∘ w) (p Ω c) = 0 :=
  w309973.iff (fun Ω _ c => by rw [w934739, C_eq_zero]; rfl) (w309973.zero (v132842.bind h fun t => v132842.par (τ := Empty) (w t)))
theorem w807418 (h : v921748 a p) (w : τ → α) : w108942 (a * (1 + 2) + card Empty + 2) fun Ω _ c => eval (c ∘ w) (p Ω c) ≠ 0 :=
  w309973.iff (fun Ω _ c => by simp only [w934739, eval_C, exists_const]; rfl) (w309973.ne (v132842.bind h fun t => v132842.par (τ := Empty) (w t)))
theorem w570589 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (h : ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0) :
    R ∈ (Ideal.span {χ}).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω), mem_vanishingIdeal_iff]
  exact fun x m => by_contra fun n => h ⟨x, m χ (Ideal.mem_span_singleton_self χ), n⟩
theorem w269440 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (i : Irreducible χ) :
    χ ∣ R ↔ ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0 :=
  ⟨fun ⟨s, e⟩ ⟨w, u, v⟩ => v (by rw [e, map_mul, u, zero_mul]), fun h => Ideal.mem_span_singleton.1
    (((Ideal.span_singleton_prime i.ne_zero).2 i.prime).radical ▸ w570589 h)⟩
theorem v885041 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ : MvPolynomial (Fin κ) Ω} : ¬ IsUnit χ ↔ ∃ w, eval w χ = 0 :=
  ⟨fun n => by_contra fun h => n (Ideal.span_singleton_eq_top.1 (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2
    (w570589 fun ⟨w, u, _⟩ => h ⟨w, u⟩)))), fun ⟨w, u⟩ h => (h.map (eval w)).ne_zero u⟩

def Q (a : ℕ) (p : C.w387038 α τ) : Prop := ∀ (γ : Type) (ι : α → γ), v921748 a fun Ω _ c => p Ω (c ∘ ι)
theorem v749107 [Fintype τ] (l : card τ + 2 ≤ a) (h : Q a p) (h' : Q a q) :
    w108942 (20 * a) fun Ω _ c => ∃ w, eval w (p Ω c) = 0 ∧ eval w (q Ω c) ≠ 0 :=
  have := w309973.ex (w309973.and (w833574 (h (α ⊕ τ) .inl) .inr) (w807418 (h' (α ⊕ τ) .inl) .inr))
  w309973.mono (by simp only [Fintype.card_empty]; omega) (w309973.iff (fun _ _ _ => exists_congr fun _ => Iff.rfl) this)
theorem v236714 [Fintype τ] [Fintype γ] {r : C.w387038 γ τ} (l : card τ + 2 ≤ a) (l' : card γ ≤ a) (h : Q a p) (U : Q a r) :
    w108942 (20 * a) fun Ω _ c => ∃ u v, p Ω c = r Ω u * r Ω v ∧ (∃ w, eval w (r Ω u) = 0) ∧ ∃ w, eval w (r Ω v) = 0 :=
  have U := U (α ⊕ (γ ⊕ γ) ⊕ τ ⊕ τ)
  have := w309973.ex (w309973.and (w309973.zero (v132842.sub (v132842.mono (a.le_add_left a) (h _ .inl)) (v132842.mul (U fun i => .inr (.inl (.inl i)))
    (U fun i => .inr (.inl (.inr i)))))) (w309973.and (w833574 (U fun i => .inr (.inl (.inl i))) fun i => .inr (.inr (.inl i)))
    (w833574 (U fun i => .inr (.inl (.inr i))) fun i => .inr (.inr (.inr i)))))
  w309973.mono (by simp only [Fintype.card_sum]; omega) (w309973.iff (fun _ _ _ => ⟨fun ⟨_, e, x, y⟩ => ⟨_, _, sub_eq_zero.1 e, ⟨_, x⟩, _, y⟩,
    fun ⟨u, v, e, ⟨w, x⟩, w', y⟩ => ⟨Sum.elim (Sum.elim u v) (Sum.elim w w'), sub_eq_zero.2 e, x, y⟩⟩) this)
def G (B k : ℕ) (p : C.w387038 α τ) : Prop := 4 ≤ B → Q (B ^ k) p
theorem w857491 (h : 4 ≤ B) (j k : ℕ) : B ^ j + B ^ k + 2 ≤ B ^ (j + k + 1) ∧ B ^ j * (B ^ k + 2) ≤ B ^ (j + k + 1) := by
  have u := Nat.one_le_pow j B (by omega)
  have v := Nat.one_le_pow k B (by omega)
  have w := Nat.mul_le_mul_left (B ^ j * B ^ k) h
  rw [pow_succ, pow_add]
  exact ⟨by nlinarith, by nlinarith⟩
theorem up (h : G B j p) (l : j ≤ k := by decide) : G B k p := fun b γ ι => v132842.mono (Nat.pow_le_pow_right (by omega) l) (h b γ ι)
theorem v910903 (t : τ) : G (α := α) B 0 fun _ _ _ => X t := fun _ _ _ => v132842.var t
theorem v477196 (i : α) : G (τ := τ) B 0 fun _ _ c => C (c i) := fun _ _ ι => v132842.par (ι i)
theorem v122109 : G (α := α) (τ := τ) B 0 fun _ _ _ => 1 := fun _ _ _ => v132842.mono zero_le_one v132842.one
theorem mul (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c * q Ω c := fun b γ ι =>
  v132842.mono (le_trans (by omega) (w857491 b j k).1) (v132842.mul (h b γ ι) (h' b γ ι))
theorem v121055 (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c - q Ω c := fun b γ ι =>
  v132842.mono (le_trans (by omega) (w857491 b j k).1) (v132842.sub (v132842.mono (Nat.le_add_right _ (B ^ k)) (h b γ ι)) (v132842.mono (Nat.le_add_left _ _) (h' b γ ι)))
theorem v078602 {r : Fin a → C.w387038 α τ} (l : a ≤ B) (h : ∀ i, G B k (r i)) : G B (k + 1 + 1) fun Ω _ c => ∑ i, r i Ω c := fun b γ ι =>
  v132842.mono (le_trans (by rw [Fintype.card_fin, pow_one]; omega) (w857491 b k 1).1) (v132842.sum fun i => h i b γ ι)
theorem v011456 {r : τ → C.w387038 α τ'} (h : G B j p) (h' : ∀ t, G B k (r t)) :
    G B (j + k + 1) fun Ω _ c => bind₁ (fun t => r t Ω c) (p Ω c) := fun b γ ι => v132842.mono (w857491 b j k).2 (v132842.bind (h b γ ι) fun t => h' t b γ ι)
theorem w357546 {N e : ℕ} (l : (e + 2) ^ (N + 2) ≤ B) (i : w213904 N e → α) : G B 1 fun _ _ c => w676138 (c ∘ i) := fun _ _ ι =>
  v132842.mono (l.trans (pow_one B).ge) (v132842.w676138 (ι ∘ i))
theorem w682631 {p : C.w387038 α (Fin (κ + 1 + 1))} (h : G B k p) : G B (k + 0 + 1) fun Ω _ c => w117276 (p Ω c) :=
  v011456 (k := 0) (r := fun t Ω _ _ => (Fin.cons 1 X : Fin (κ + 1 + 1) → MvPolynomial (Fin (κ + 1)) Ω) t) h (Fin.cases v122109 fun t => v910903 t)
theorem w642207 {M δ : ℕ} (σ : w681938 M κ δ) (l : M + 1 ≤ B) {p : C.w387038 (Fin σ.s) (Fin (κ + 1 + 1))} (h : G B k p) :
    G B (k + 3 + 1) fun Ω _ c => σ.π c (p Ω c) :=
  v011456 (r := fun t Ω _ c => (Fin.cons (X (σ.e 0)) (Fin.cons (∑ i, C (c (σ.n i)) * X i) fun j => X (σ.e j.succ)) :
    Fin (κ + 1 + 1) → MvPolynomial (Fin (M + 1)) Ω) t) h
    (Fin.cases (up (v910903 _)) (Fin.cases (v078602 l fun i => mul (v477196 (σ.n i)) (v910903 i)) fun _ => up (v910903 _)))

theorem w500833 (w632206 : w868753) (fr : w846000) : w473210 := by
  intro M κ δ σ K F _ _ _ _ _ _ g β b le ty hy
  have km : κ + 1 ≤ M + 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding σ.e
  unfold w681938.Le at le
  have sz : ∀ e N, e ≤ g → N ≤ g + 1 → (e + 2) ^ (N + 2) ≤ T 2 g := fun e N u v =>
    w560616 2 0 ((Le.v570375 (le_trans (by omega) (w765902 0 _))).pow (Le.v570375 (le_trans (by omega) (w765902 0 _))))
  have tr : ∀ {a} {P : w386578 (Fin σ.s)}, w108942 a P → a ≤ 20 * T 2 g ^ 59 → (P K β ↔ P F b) := fun d l =>
    w632206 _ K F _ β b _ ⟨ty.1, fun R r => have e := w938509 (j := 8) (l.trans (w560616 (n := 11) 3 2 ((Le.v952775 (a := 20)).mul ((Le.v570375 le_rfl).pow Le.v952775))))
      ty.2 R ⟨r.1.trans e, r.2.trans (Nat.pow_le_pow_right two_pos e)⟩⟩ d
  have w889255 : g + 65536 ≤ T 2 g := w765902 2 _
  generalize T 2 g = B at sz tr w889255
  have w529457 : 4 ≤ B := by omega
  have Z : B ≤ B ^ 59 := Nat.le_self_pow (by omega) B
  have cf : card (Fin (κ + 1)) + 2 ≤ B ^ 59 := le_trans (by rw [Fintype.card_fin]; clear Z; omega) Z
  have w020316 : B ^ 59 ≤ 20 * B ^ 59 := Nat.le_mul_of_pos_left _ (by decide)
  have sd := sz σ.d (κ + 1) (by omega) (by omega)
  have H := w357546 sd σ.h
  have A := fun i => w357546 sd (σ.a i)
  have Φ := fun i => w357546 (sz δ M (by omega) (by omega)) (σ.f i)
  have χ := up (k := 59) (w682631 H) (by decide) w529457
  have nd : ∀ {R : C.w387038 (Fin σ.s) (Fin (κ + 1))}, G B 59 R → ((∃ w, eval w (w117276 (σ.H β)) = 0 ∧ eval w (R K β) ≠ 0) ↔
      ∃ w, eval w (w117276 (σ.H b)) = 0 ∧ eval w (R F b) ≠ 0) := fun h =>
    have := tr (v749107 cf χ (h w529457)) le_rfl; this
  have w403806 : Irreducible (w117276 (σ.H β)) := by
    have z := mt (tr (w309973.zero (χ _ id)) w020316).1 hy.w403806.ne_zero
    refine ⟨v885041.2 (((nd (up v122109)).2 ((v885041.1 hy.w403806.1).imp fun w h => ⟨h, by simp⟩)).imp fun w h => h.1), fun u v e => by_contra fun n => ?_⟩
    have dg := ((fr K κ σ.d).2.2.2 (β ∘ σ.h)).1
    obtain ⟨u, rfl⟩ := (fr K κ σ.d).2.2.1 u ((totalDegree_le_of_dvd_of_isDomain ⟨v, e⟩ z).trans dg)
    obtain ⟨v, rfl⟩ := (fr K κ σ.d).2.2.1 v ((totalDegree_le_of_dvd_of_isDomain ⟨_, e.trans (mul_comm _ _)⟩ z).trans dg)
    have c : (σ.d + 1) ^ (κ + 1 + 1) ≤ B := ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans sd
    obtain ⟨x, y, w223984, y2, w501625⟩ := (tr (v236714 cf (le_trans (by simpa only [Fintype.card_fun, Fintype.card_fin] using c) Z) χ
      (up (k := 59) (w682631 (w357546 sd id)) (by decide) w529457)) le_rfl).1 ⟨u, v, e, v885041.1 (not_or.1 n).1, v885041.1 (not_or.1 n).2⟩
    exact (hy.w403806.isUnit_or_isUnit w223984).elim (v885041.2 y2) (v885041.2 w501625)
  have w396367 : ∀ {R : C.w387038 (Fin σ.s) (Fin (κ + 1))}, G B 59 R → (w117276 (σ.H β) ∣ R K β ↔ w117276 (σ.H b) ∣ R F b) := fun h =>
    (w269440 w403806).trans ((not_congr (nd h)).trans (w269440 hy.w403806).symm)
  have w470490 : ∀ {R : C.w387038 (Fin σ.s) (Fin (M + 1))}, G B 50 R → (σ.v251885 β (R K β) ↔ σ.v251885 b (R F b)) := fun h =>
    w396367 (up (v011456 h fun i => w682631 (A i)))
  have π := fun i => w642207 σ (by omega) (A i)
  have o : β (σ.h σ.μ) = 1 := by
    simpa [sub_eq_zero, hy.one] using tr (w833574 (τ := Empty) (v132842.sub (v132842.par (σ.h σ.μ)) (v132842.mono zero_le_one v132842.one)) Empty.elim)
      (le_trans (le_trans (by decide) ((Nat.le_add_left 65536 g).trans w889255)) (Z.trans w020316))
  have w555256 : ∀ i : Fin (M + 1), G (α := Fin σ.s) B 1 fun _ _ _ => X i ^ (σ.t + δ) := fun i _ _ _ =>
    v132842.mono (by rw [pow_one]; omega) (v132842.pow _ (v132842.var i))
  exact ⟨o, w403806, mt (w470490 (up (v910903 _))).1 hy.del, fun j => (w396367 (up (v121055 (w682631 (A _)) (mul (w682631 (A _)) (v910903 _))))).2 (hy.w074208 j),
    (w470490 (up (v011456 (w642207 σ (by omega) H) Φ))).2 hy.on, fun i => (w470490 (up (v011456 (v121055 (mul (π i) (v910903 _)) (mul (π _) (v910903 i))) Φ))).2 (hy.eq i),
    mt (w470490 (up (v011456 (mul (v910903 _) (π _)) Φ))).1 hy.off, fun i => (w470490 (up (v121055 (w555256 i) (v078602 (by omega) fun l =>
      mul (w357546 (sz σ.t M (by omega) (by omega)) (σ.c i l)) (Φ l))))).2 (hy.w234448 i)⟩

end w438756.w688618
