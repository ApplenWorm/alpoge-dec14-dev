import P.M10239

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979.w189600
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888
open w357961.w080701 (w702044)

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem w206469 {ω : ι → ℝ} {c : ℝ} {F : MvPolynomial (Fin 2) (w702044 p)} {δ : ℕ} (hF : F.IsHomogeneous δ)
    {x y : w090445 p 2 ι} (hx : x ∈ w271546 p _ (w702044 p) ω c) (hy : y ∈ w271546 p _ (w702044 p) ω c) :
    aeval ![x, y] F ∈ w271546 p _ (w702044 p) ω (δ * c) :=
  w145449 ω c δ (w951917 hF hx hy)

theorem w562807 {σ : Type} {ω : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : σ → w090445 p 2 ι)
    (hx : ∀ i, x i ∈ w271546 p _ (w702044 p) ω c) (F : MvPolynomial σ (w702044 p)) :
    aeval x F ∈ w271546 p _ (w702044 p) ω (F.totalDegree * c) := by
  have h1 : (1 : w090445 p 2 ι) ∈ w271546 p _ (w702044 p) ω 0 := by
    rw [w606670]; intro a ha
    rw [← C_1, C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; simp [v957260]
  have w728137 : ∀ (d : σ →₀ ℕ) (s : Finset σ), ∏ i ∈ s, x i ^ d i ∈ w271546 p _ (w702044 p) ω (∑ i ∈ s, (d i : ℝ) * c) := by
    classical
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s w994966 ih =>
      rw [Finset.prod_insert w994966, Finset.sum_insert w994966]
      exact w294710 (w539713 (hx a) _) ih
  have hsum : aeval x F = ∑ d ∈ F.support, aeval x (monomial d (F.coeff d)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w497118 ?_ (w728137 d d.support))
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := le_totalDegree hd
  exact_mod_cast (show ∑ i ∈ d.support, d i ≤ F.totalDegree from this)

theorem w904276 (g : MvPolynomial ι ℤ) : w899055 p 2 g ∈ w271546 p _ (w702044 p) 1 g.totalDegree := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := w562807 (p := p) (ω := 1) zero_le_one
    (fun l : ι => (w317477 p (fun _ : ι => 2) (w702044 p) l).coeff 0 ^ p ^ (2 - 1)) (fun l => by
      simp only [w317477, WittVector.coeff_mk, Nat.ofNat_pos, dite_true, Nat.add_one_sub_one, pow_one]
      exact w400562 _ p (le_of_eq (by simp only [w269440, Pi.one_apply, one_mul]; field_simp; ring)))
    (map (Int.castRingHom (w702044 p)) g)
  refine w497118 ?_ h
  rw [mul_one]
  exact_mod_cast Finset.sup_mono (support_map_subset _ _)

variable {r : ℕ} (f : v943885 r)

def v721114 (x : WittVector p (w090445 p 2 (w667447 r))) : Prop :=
  x.coeff 0 ∈ w271546 p _ (w702044 p) 1 (1 / p) ⊓ w271546 p _ (w702044 p) (fun l => (v668546 r l : ℝ)) (1 / p) ∧
    x.coeff 1 ∈ w271546 p _ (w702044 p) 1 1 ⊓ w271546 p _ (w702044 p) (fun l => (v668546 r l : ℝ)) 1

theorem w354196 (l : w667447 r) (hl : v668546 r l = 1) : v721114 (p := p) (symbol p 2 (X l)) := by
  have hX : ∀ {ω : w667447 r → ℝ} {γ : ℝ} (v : v973332 fun _ : w667447 r => 2), ω v.1.1 * w269440 p v ≤ γ →
      (X v : w090445 p 2 (w667447 r)) ∈ w271546 p _ (w702044 p) ω γ := fun v h => by
    simpa using w400562 (p := p) v 1 (by simpa using h)
  rw [v721114, w761136, w124379]
  refine ⟨⟨hX _ ?_, hX _ ?_⟩, ⟨hX _ ?_, hX _ ?_⟩⟩ <;> simp only [hl, Pi.one_apply, Nat.cast_one, one_mul] <;>
    first | exact le_of_eq (w131771 _ rfl) | exact le_of_eq (w600773 _ rfl)

theorem v436379 (hs : w672365) (hp : p ≠ 2) {x y : WittVector p (w090445 p 2 (w667447 r))} (hx : v721114 x)
    (hy : v721114 y) : v721114 (x + y) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : ∀ ω : w667447 r → ℝ, x.coeff 0 ∈ w271546 p _ (w702044 p) ω (1 / p) → y.coeff 0 ∈ w271546 p _ (w702044 p) ω (1 / p) →
      aeval ![x.coeff 0, y.coeff 0] (v978183 p) ∈ w271546 p _ (w702044 p) ω 1 := fun ω h₁ h₂ => by
    have := w206469 (hs p hp).1 h₁ h₂
    rwa [mul_one_div_cancel hp0] at this
  refine ⟨?_, ?_⟩
  · rw [WittVector.add_coeff_zero]; exact add_mem hx.1 hy.1
  · rw [w059716 hs hp]
    exact add_mem (add_mem hx.2 hy.2) ⟨hc _ hx.1.1 hy.1.1, hc _ hx.1.2 hy.1.2⟩

theorem w932133 (hs : w672365) (hp : p ≠ 2) (g : MvPolynomial (w667447 r) ℤ)
    (hg : g = f.v206528 ∨ g = f.snd) : v721114 (symbol p 2 g) := by
  have ha := w354196 (p := p) (Sum.inl 0 : w667447 r) rfl
  have hb := w354196 (p := p) (Sum.inl 1 : w667447 r) rfl
  have hab : v721114 (p := p) (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (w667447 r) ℤ)) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (w667447 r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _]
    exact v436379 hs hp ha hb
  rcases hg with rfl | rfl
  · simp only [v943885.v206528]
    generalize f.v761929 = i
    fin_cases i
    · exact ha
    · exact hb
    · exact hab
  · simp only [v943885.snd]
    generalize f.v761929 = i
    fin_cases i
    · exact hb
    · exact ha
    · exact ha

theorem w121607 (hs : w672365) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (w702044 p)} (hh : w628215 B A) :
    v449027 B A (symbol p 2 f.v206528) (symbol p 2 f.snd) ∈ w271546 p _ (w702044 p) 1 3 := by
  obtain ⟨δ, hB, hA, -, h2⟩ := hh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := w932133 f hs hp _ (Or.inl rfl)
  have hy := w932133 f hs hp _ (Or.inr rfl)
  have hpp : (p : ℝ) * (1 / p) = 1 := by field_simp
  have hδ : (δ : ℝ) * (1 / p) ≤ 1 := by
    rw [mul_one_div, div_le_one hp0]; exact_mod_cast (by omega : δ ≤ p)
  have hW : w616948 (symbol p 2 f.v206528) (symbol p 2 f.snd) ∈ w271546 p _ (w702044 p) 1 2 :=
    sub_mem (w497118 (by rw [hpp]; norm_num) (w294710 (w539713 hx.1.1 p) hy.2.1))
      (w497118 (by rw [hpp]; norm_num) (w294710 (w539713 hy.1.1 p) hx.2.1))
  rw [v449027]
  refine add_mem (w497118 ?_ (w294710 (w206469 hB hx.1.1 hy.1.1) hW))
    (w497118 ?_ (w294710 (w294710 (w539713 hx.1.1 p) (w539713 hy.1.1 p)) (w206469 hA hx.1.1 hy.1.1)))
  · linarith
  · rw [hpp]; linarith

theorem w361511 (hs : w672365) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (w702044 p)} (hh : w628215 B A) :
    w899055 p 2 f.lead * v449027 B A (symbol p 2 f.v206528) (symbol p 2 f.snd) ∈ w271546 p _ (w702044 p) 1 (w807820 r) := by
  have hX : ∀ l : w667447 r, (X l : MvPolynomial (w667447 r) ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have hfst : f.v206528.totalDegree ≤ 1 := by
    simp only [v943885.v206528]; generalize f.v761929 = i
    fin_cases i
    · exact hX _
    · exact hX _
    · exact (totalDegree_add _ _).trans (max_le (hX _) (hX _))
  have hsnd : f.snd.totalDegree ≤ 1 := by
    simp only [v943885.snd]; generalize f.v761929 = i
    fin_cases i <;> exact hX _
  have hunit : f.v791575.totalDegree ≤ 1 := by
    simp only [v943885.v791575]; split_ifs
    · exact hX _
    · simp
  have htop : f.top.totalDegree ≤ 2 := by
    simp only [v943885.top]; split_ifs
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_
      · have := hX (Sum.inr (f, 3)); simp only [v943885.w185648]; omega
      · have := hX (Sum.inr (f, 4)); simp only [v943885.w185648]; omega
    · omega
  have hlead : f.lead.totalDegree ≤ 3 * f.e := by
    have h2 : (f.w185648 2).totalDegree ≤ 1 := hX _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)))
      (totalDegree_pow _ _)).trans ?_
    have := Nat.mul_le_mul_left 2 hunit
    have := Nat.mul_le_mul_left f.e h2
    have := Nat.mul_le_mul_left (f.e - 1) htop
    have : 1 ≤ f.e := by rcases f with x | x <;> simp [v943885.e]
    zify [this] at *
    nlinarith
  have he : f.e ≤ r ^ 2 + 1 := by
    rcases f with x | x
    · simp only [v943885.e, Sum.elim_inl]; have := x.2.2.1.isLt; omega
    · simp [v943885.e]
  have w424931 : 3 * f.e + 3 ≤ w807820 r := by
    have h3 : 3 * (r ^ 2 + 1) + 3 ≤ 8 * (r + 1) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le r, Nat.zero_le (r ^ 2)]
    simp only [w807820]; omega
  refine w497118 ?_ (w294710 (w904276 f.lead) (w121607 f hs hp hh))
  have : (f.lead.totalDegree : ℝ) + 3 ≤ w807820 r := by exact_mod_cast (by omega : f.lead.totalDegree + 3 ≤ w807820 r)
  exact this

end w439130.Flat.v033979.w189600

namespace w439130.Flat.v033979

theorem w541444 : w046173 := by
  intro hs p _ r f 𝒲 o G B A hp he hh hg
  exact ⟨w189600.w121607 f hs hp hh, w189600.w361511 f hs hp hh,
    w197696.w851822 f hs hp he hh hg⟩

end w439130.Flat.v033979
