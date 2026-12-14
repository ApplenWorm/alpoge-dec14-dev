module
public import P.M18906
public import P.M06071
public import P.M77688
public import P.M22699
public import P.M89716
public import P.M20988

@[expose] public section
namespace w387988

open UpperHalfPlane MvPolynomial

private theorem w126996 {ι : Type*} (a : MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Polynomial.C a) = MvPolynomial.rename some a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [MvPolynomial.optionEquivLeft_symm_C_C]
  | add a b ha hb => rw [Polynomial.C_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [Polynomial.C_mul, map_mul, map_mul, ha, MvPolynomial.optionEquivLeft_symm_C_X,
      MvPolynomial.rename_X]

private theorem w372237 {ι κ : Type*} (Q : Polynomial (MvPolynomial κ ℤ))
    (φ : MvPolynomial κ ℤ →+* MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Q.map φ) =
      ∑ n ∈ Q.support, MvPolynomial.rename some (φ (Q.coeff n)) * MvPolynomial.X none ^ n := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum, map_mul, map_pow, w126996,
    MvPolynomial.optionEquivLeft_symm_X]


theorem w349434 {ι : Type*} (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (w996617 p) = w996617 p ^ l) (s : Finset ι) {A : ℕ}
    {F H : ι → ℍ → ℂ} {c : ι → ℕ → ℂ} (hc : ∀ i ∈ s, ∀ n, c i n ∈ w012249 p)
    (hF : ∀ i ∈ s, w899367 p (l * A) (F i) (c i))
    (hH : ∀ i ∈ s, w899367 p (l * A) (H i) fun n => σ (c i n)) :
    w047692 p (w470203 (w012249 p) l) fun τ =>
      ∏ j : Fin l, (MvPolynomial.X none - ∑ i ∈ s, MvPolynomial.X (some i) *
          MvPolynomial.C (F i (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l)))) -
        (MvPolynomial.X none ^ l -
          ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have w308160 : 0 < l := hl.pos
  have hR : ∀ x ∈ w012249 p, ∀ y ∈ (w012249 p).toAddSubgroup,
      x * y ∈ (w012249 p).toAddSubgroup := fun x hx y hy => (w012249 p).mul_mem hx hy
  have hM : ∀ x ∈ w012249 p, ∀ y ∈ w470203 (w012249 p) l,
      x * y ∈ w470203 (w012249 p) l := fun x hx y hy => w854121 hx hy
  obtain ⟨Q, hQ⟩ := w070511 l hl
  obtain ⟨Φ, hΦ⟩ := w728687 l hl s
  obtain ⟨g, hg⟩ : ∃ g : ι → ℕ → ℍ → ℂ,
      ∀ i r, g i r = if i ∈ s then w714274 p A l r (c i) else 0 := ⟨_, fun _ _ => rfl⟩
  have hgs : ∀ i ∈ s, ∀ r, g i r = w714274 p A l r (c i) := fun i hi r => by simp [hg, hi]
  have hgx : ∀ i r, w431735 p (w012249 p).toAddSubgroup (g i r) := by
    intro i r
    by_cases hi : i ∈ s
    · rw [hgs i hi]
      exact ⟨A, fun n => c i (l * n + r), fun n => hc i hi _,
        w966521 hp w308160 (hF i hi) r⟩
    · simp only [hg, hi, ↓reduceIte]
      exact w431735.const (zero_mem _)
  obtain ⟨G, hG⟩ : ∃ G : ℍ → Fin l → MvPolynomial ι ℂ,
      ∀ τ r, G τ r = ∑ i ∈ s, MvPolynomial.X i * MvPolynomial.C (g i r τ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℍ → Fin l → MvPolynomial ι ℂ, ∀ τ r, Ψ τ r =
      MvPolynomial.eval₂ (Int.castRingHom _)
        (fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) Φ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → ℍ → ℂ, ∀ i τ, E i τ =
      ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
        (g i r τ ^ l - w714274 p A l r (fun n => σ (c i n)) (w932128 l none τ)) :=
    ⟨_, fun _ _ => rfl⟩
  have w860779 : ∀ r, w047692 p (w012249 p).toAddSubgroup fun τ => G τ r := by
    intro r
    simp only [hG]
    exact w047692.v078602 s fun i _ =>
      w047692.mul hp hR (w373945 i) (w341045 (hgx i r))
  have w255491 : w047692 p (w012249 p).toAddSubgroup fun τ =>
      (MvPolynomial.C (Function.Periodic.qParam p τ) : MvPolynomial ι ℂ) :=
    w341045 (w432022 _)
  have w537358 : w047692 p (w012249 p).toAddSubgroup fun τ =>
      ∑ n ∈ Q.support, MvPolynomial.rename some (MvPolynomial.eval₂ (Int.castRingHom _)
        (fun k => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ))
        (Q.coeff n)) *
        MvPolynomial.X none ^ n := by
    refine w047692.v078602 _ fun n _ => w047692.mul hp hR ?_
      (w047692.pow hp (w373945 none) n)
    refine w047692.rename (Option.some_injective _) (w047692.eval₂ hp (Q.coeff n)
      (h := fun k τ => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ)) ?_)
    rintro (_ | r)
    · exact w255491
    · exact w860779 r
  have w390048 : w047692 p (w012249 p).toAddSubgroup fun τ =>
      MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    refine w047692.rename (Option.some_injective _) (w047692.v078602 _ fun r _ =>
      w047692.mul hp hR (w047692.pow hp w255491 r) ?_)
    simp only [hΨ]
    exact w047692.eval₂ hp Φ fun i =>
      w047692.mul hp hR (w373945 i) (w341045 (hgx i r))
  have w169809 : ∀ i ∈ s, w431735 p (w470203 (w012249 p) l) (E i) := by
    intro i hi
    have : E i = fun τ => E i τ := rfl
    rw [this]
    simp only [hE]
    refine w431735.v078602 _ fun r _ => w431735.mul hp (I := (w012249 p).toAddSubgroup)
      (fun x hx y hy => w854121 hx hy)
      (w431735.pow hp (w432022 _) r) ?_
    rw [hgs i hi]
    exact w431735.w206003 p l hl hσ (fun n => hc i hi (l * n + r))
      (w966521 hp w308160 (hF i hi) r) (w966521 hp w308160 (hH i hi) r)
  have hfin := (((w047692.w396044 l (w537358.v121055 w390048)).v121055 (w047692.v078602 s fun i hi =>
    w047692.mul hp hM (w047692.pow hp (w373945 (some i)) l)
      (w341045 (w169809 i hi)))))
  convert hfin using 1
  funext τ
  have w728137 := w621065 hp w308160 s hF τ
  have w176743 : (fun r : Fin l => ∑ i ∈ s, MvPolynomial.X i *
      MvPolynomial.C (w714274 p A l r (c i) τ)) = G τ := by
    funext r
    rw [hG]
    exact Finset.sum_congr rfl fun i hi => by rw [hgs i hi]
  rw [w176743, w923046 hQ] at w728137
  have w462571 : ∀ r : Fin l, G τ r ^ l =
      ∑ i ∈ s, MvPolynomial.X i ^ l * MvPolynomial.C (g i r τ ^ l) + l * Ψ τ r := by
    intro r
    have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial ι ℂ))
      fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) hΦ
    simpa [hG, hΨ, map_sum, mul_pow] using this
  have hk : ((w932128 l none τ : ℍ) : ℂ) = l * τ := by
    have w588651 : 0 < ((l : ℂ) * τ).im := by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr w308160 : (0 : ℝ) < l) τ.im_pos
    simp only [w932128]
    rw [ofComplex_apply_of_im_pos w588651]
  have w076112 : ∀ i ∈ s, H i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
      w714274 p A l r (fun n => σ (c i n)) (w932128 l none τ) := by
    intro i hi
    have h1 := (hH i hi).w058740 hp w308160 (w932128 l none τ) 0
    have h2 : ofComplex ((((w932128 l none τ : ℍ) : ℂ) + p * ((0 : ℕ) : ℂ)) / l) = τ := by
      simp [hk, w308160.ne', ofComplex_apply]
    have h3 : Function.Periodic.qParam ((l : ℝ) * p) (w932128 l none τ) =
        Function.Periodic.qParam p τ := by
      simp only [Function.Periodic.qParam, hk]
      congr 1
      push_cast
      have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w308160.ne'
      have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [div_eq_div_iff (mul_ne_zero hl' hp') hp']
      ring
    rw [h2] at h1
    rw [h1]
    simp [h3]
  have w430404 : ∀ i ∈ s, E i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l -
      H i τ := by
    intro i hi
    rw [hE, w076112 i hi, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hsum : MvPolynomial.rename some (∑ r : Fin l,
      MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * G τ r ^ l) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) +
      (l : MvPolynomial (Option ι) ℂ) * MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    simp only [w462571, mul_add, Finset.sum_add_distrib, map_add, Finset.mul_sum, map_sum, map_mul,
      map_pow, map_natCast, MvPolynomial.rename_X, MvPolynomial.rename_C]
    rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring
  rw [w728137, map_add, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.optionEquivLeft_symm_X,
    w126996, hsum, w372237, MvPolynomial.coe_eval₂Hom]
  have w691889 : ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (E i τ) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) -
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [w430404 i hi, map_sub, mul_sub]
  rw [w691889]
  ring

end w387988
