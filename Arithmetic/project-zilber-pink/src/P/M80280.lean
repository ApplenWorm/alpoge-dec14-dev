import P.M77392

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.Z.w321247
open MvPolynomial w399838.K w060607
open scoped Classical
variable {κ τ : Type} [Fintype κ] [Fintype τ] {N : ℕ}

def ext (S : Set κ) (μ : w463224 S N) : w463224 κ N := fun j => if h : j ∈ S then μ ⟨j, h⟩ else 0
def w348348 (V : (κ → ℂ) → Prop) (g a b : MvPolynomial κ ℂ) (S : Set κ) (e : Fin N → MvPolynomial S ℂ) : Prop := ∀ y z, V y →
  ¬ eval y b = 0 → z * eval y b = eval y a * eval y g → z ^ N + ∑ i : Fin N, eval (y ∘ Subtype.val) (e i) * z ^ i.1 = 0
abbrev w201609 (κ τ : Type) (N : ℕ) := (w463224 κ N → ℂ) × (w463224 κ N → ℂ) × (τ → Fin N → w463224 κ N → ℂ)
theorem w931225 (o : w524132 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : w671894 N V) {g : MvPolynomial κ ℂ}
    (hg : v071449 N g) (S : Set κ) (t : τ) : w671894 (A 1 N) fun p : Unit × w201609 κ τ N =>
      w348348 V g (w855738 p.2.1) (w855738 p.2.2.1) S fun i => w855738 (p.2.2.2 t i ∘ ext S) := by
  have : w219439 (w407511 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : w219439 (w407511 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (w673381.v376620 (s := w407511 o) hV).comp
  have := v921748.w130823 (s := w407511 o) hg
  unfold w348348
  exact w078961 o
theorem w643113 (o : w524132 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : w671894 N V) :
    (w671894 (A 1 N) fun p : Unit × w201609 κ τ N => ∃ y, V y ∧ ¬ eval y (w855738 p.2.1) * eval y (w855738 p.2.2.1) = 0) ∧ v811181 ℂ (w201609 κ τ N) ≤ A 1 N ∧
      N * N ≤ A 1 N := by
  have : w219439 (w407511 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : w219439 (w407511 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (w673381.v376620 (s := w407511 o) hV).comp
  exact ⟨w078961 o, w294069 o _, w294069 o _⟩
theorem v537254 (o : w524132 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : w671894 N V)
    {g : τ → MvPolynomial κ ℂ} (hg : ∀ t, v071449 N (g t)) (S : τ → Set κ) {a b : MvPolynomial κ ℂ} (ha : a.totalDegree ≤ N)
    (hb : b.totalDegree ≤ N) (e : ∀ t, Fin N → MvPolynomial (S t) ℂ) (he : ∀ t i, (e t i).totalDegree ≤ N)
    (n : ∃ y, V y ∧ ¬ eval y a * eval y b = 0) (h : ∀ t, w348348 V (g t) a b (S t) (e t)) :
    ∃ a b, v071449 (A 4 N) a ∧ v071449 (A 4 N) b ∧ (∃ y, V y ∧ ¬ eval y a * eval y b = 0) ∧
      ∀ t, ∃ e : Fin N → MvPolynomial (S t) ℂ, (∀ i, v071449 (A 4 N) (e i)) ∧ w348348 V (g t) a b (S t) e := by
  obtain ⟨d, c, m⟩ := w643113 o hκ hτ hV
  have l : ∀ j R, R ≤ A j R := fun j R => Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) j R
  have u : ∀ R, v811181 ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le (Nat.zero_le _)
  obtain ⟨⟨x, ⟨x1, w838305⟩, r⟩, -⟩ := v783589.w180934 Unit (w201609 κ τ N) (A 1 N) (o.trans (l 1 N)) (u _) c (fun _ p => (∃ y, V y ∧
      ¬ eval y (w855738 p.2.1) * eval y (w855738 p.2.2.1) = 0) ∧ ∀ t, w348348 V (g t) (w855738 p.2.1) (w855738 p.2.2.1) (S t) fun i => w855738 (p.2.2.2 t i ∘ ext (S t)))
    (fun _ _ _ _ q k => ⟨d _ _ _ _ q k.1, fun t => w931225 o hκ hτ hV (hg t) (S t) t _ _ _ _ q (k.2 t)⟩) () ()
    (fun μ => a.coeff (w097175 μ), fun μ => b.coeff (w097175 μ), fun t i μ => (e t i).coeff (w097175 fun j => μ j.1)) (by
      have : ∀ t i, w855738 ((fun μ : w463224 κ N => (e t i).coeff (w097175 fun j : S t => μ j.1)) ∘ ext (S t)) = e t i := fun t i =>
        (congrArg w855738 (funext fun μ => congrArg (fun ν => (e t i).coeff (w097175 ν)) (funext fun j => dif_pos j.2))).trans (w063568 (he t i))
      simp only [w063568 ha, w063568 hb, this]
      exact ⟨n, h⟩)
  have s : w436018 ℂ (A 4 N) x := v783589.w761550.1 Unit (w201609 κ τ N) (A 3 N) (o.trans (l 3 N)) (u _) (c.trans (l 2 _)) () x (fun j => j.elim) r
  have k := (Nat.mul_le_mul_right N hκ).trans (m.trans (l 3 _))
  exact ⟨_, _, w584807 (fun μ => s (.inl (μ, ()))) k, w584807 (fun μ => s (.inr (.inl (μ, ())))) k, x1, fun t =>
    ⟨_, fun i => w584807 (fun μ => s (.inr (.inr (t, i, ext _ μ, ())))) ((Nat.mul_le_mul_right N (Fintype.card_subtype_le _)).trans k), w838305 t⟩⟩

end w399838.Z.w321247
