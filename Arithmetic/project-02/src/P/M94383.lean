module
public import P.M46906

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open w357961 w357961.w560388.w846893 NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307
open w439130.V.w618655
open w439130.V.w618655.v477383
open w439130.v896959 (w168457 w627752)
open Fintype (card)

private theorem w976274.w327501 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

private theorem w976274.w121140 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := hG.w327501 x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

private theorem w586498 {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w166390 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    w271546 p (fun _ : ν => n) K 1 (k : ℝ) ≤ w271546 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  w606670.2 fun b hb => (w606670.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem w304678 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : w300491 p κ (v129527 K fun _ : ι => n)) (h : k ≤ k') :
    w783971 p K n k r ≤ w783971 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w166390 h))

private theorem w942385 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α}
    {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : w363468 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    w363468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, w152520, w606593, hH⟩ := h
  refine ⟨𝒳, h1.trans (w166390 hk), h2, fun Q hQ => ?_, H, w152520, w606593,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (w304678 _ hk) _) (w166390 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, w166390 hk hB,
    SetLike.le_def.1 (mul_le_mul' (w304678 _ hk) (w166390 hk)) hB'⟩

private theorem w661677 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : w980936 den num k ρ J c z τ M) (hk : k ≤ k') (w513829 : 0 ≤ J) :
    w980936 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  w330723 := h.w330723
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) w513829)⟩

private theorem w449299 (F : Type) [Field F] [NumberField F] : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [w439130.v896959.w627752]
  linarith

theorem w082065 : w434309 := by
  intro a G G' w424931 w378697 bound w652370 γ α β σ _ _ _ _ den num e u n k d κ g Q r hσ hn hk hg
    hden hnum hr
  classical
  have hG := w424931.1
  have hmono := hG.1
  have w070265 := (bound γ α den g hden).1
  have w238911 := fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, w225853⟩ := w378697 n g hn
  set A : ℕ := k * (d * k * t + 1) with hA
  obtain ⟨E, k', w348608, hk'⟩ := w225853 k κ A
  set w648733 : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + d + A + A + κ + E + card γ + card α + card β + card σ ≤ w648733 := by
    omega
  obtain ⟨ρ, hρ, w137697⟩ := w652370 γ α β σ den num e u n (max k k') d A A κ E w648733 Q r hσ hn hsize
    (w586498 hden (by omega)) (fun l => w586498 (hnum l) (by omega)) hr
  have hg1 : 2 * g ≤ G g := by have := hG.w121140 g; omega
  have w342257 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hg2 : g ≤ G (G g) := by
    have h1 := hG.w121140 g
    have h2 := hG.w121140 (G g)
    omega
  have w427030 : A ≤ G (G (G g)) := by
    refine le_trans ?_ (hG.w327501 _)
    have w053627 : k ≤ G (G g) := by omega
    have w469865 : d ≤ G (G g) := by omega
    have h1 : d * k * t ≤ G (G g) * G (G g) * G (G g) :=
      Nat.mul_le_mul (Nat.mul_le_mul w469865 w053627) w342257
    have h2 : A ≤ G (G g) * (G (G g) * G (G g) * G (G g) + 1) :=
      Nat.mul_le_mul w053627 (by omega)
    refine h2.trans ?_
    set y := G (G g)
    nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
  have hg3 : g ≤ G (G (G g)) := hg2.trans (by have := hG.w121140 (G (G g)); omega)
  have w175717 : E + k' ≤ G (G (G (G (G g)))) := by
    refine w348608.trans (hmono ?_)
    have := hG.w121140 (G (G (G g)))
    omega
  have w253273 : w648733 ≤ G (G (G (G (G (G g))))) := by
    have h4 := hG.w121140 (G (G (G g)))
    have h5 := hG.w121140 (G (G (G (G g))))
    have w911673 := hG.w121140 (G (G (G (G (G g)))))
    omega
  have w616420 : G w648733 ≤ G' g := by
    refine (hmono w253273).trans ?_
    refine le_trans ?_ (w424931.2 g)
    have w376869 := hG.w121140 (G (G (G (G (G (G (G g)))))))
    have h7 := hG.w121140 (G (G (G (G (G (G g))))))
    have w004267 := hG.w121140 (G (G (G (G (G (G (G (G g))))))))
    have w089285 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [w089285]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G w648733 := by positivity
  have w401770 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) w616420) w401770.le), ?_⟩
  intro F _ _ hd J γ' c z τ M hP hγ hnorm w887369
  have w513829 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((w449299 F).trans hP.discr)) w401770.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (Real.log_nonneg (le_max_left _ _)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have w532320 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine w137697 F hd J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (w661677 hP (le_max_left _ _) w513829.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (A : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp w729626 s w594804
    exact w942385 (hk' p (w080701.w702044 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (w070265 _ _) (fun l => w238911 l _ _) w594804
      hτ (w887369 p (lt_of_le_of_lt (le_max_left _ _) hp) w729626 s)) (le_max_right _ _)

end w439130.V.v817492
