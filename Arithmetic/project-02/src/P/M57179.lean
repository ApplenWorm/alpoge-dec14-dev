module
public import P.M72557
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870
open NumberField w439130.V w439130.V.w618655 w667230

namespace w378137

theorem w211533 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem v122144 {K F : Type} [Field K] [Field F] (z : v294081 K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [v294081.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

theorem w311359 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
    {a b : ℕ} (h : a ≤ b) : w.bound (v038148 a) ≤ w.bound (v038148 b) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have hc₀ : 0 < c :=
    Nat.pos_of_ne_zero fun h₀ => (Nat.factorial_pos b).ne' (by rw [hc, h₀, mul_zero])
  have hN : v038148 b = v038148 a * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w (v038148 a) ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem w565809 (hC : w478902) {k : Type} [Field k] [NumberField k] {V : w667230 k}
    {q s : ℕ} (𝒜 : V.v420879 q s) (O : ValuationSubring V.K) (hO : ∀ c : ℚ, (c : V.K) ∈ O) :
    ∃ i, ∀ j, 𝒜.t i j ∈ O := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    w032380.w733639 (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, fun j => hx _ ((𝒜.w817967 i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

abbrev w328027 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s) :
    w198150 where
  K := V.K
  τ := Fin V.dim
  y := 𝒜.τ
  indep := 𝒜.independent

theorem v815322 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s) :
    V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

end w378137

open w378137 in
theorem w428541 : w378137 := by
  intro hL hC G G' hGG' hS hT hP g k _ _ V q s 𝒜 hsize F _ _ _ P w654338
  obtain ⟨hG, hG'⟩ := hGG'
  have hmono := Function.monotone_iterate_of_id_le (w424165 hG)
  have h₁ : g ≤ G g := w424165 hG g
  have h₂ : G g ≤ G (G g) := w424165 hG _
  have h₃ : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99) g).trans (hG' g)
  have h₄ : G (G (G g)) ≤ G' g := (hmono (by norm_num : 3 ≤ 99) g).trans (hG' g)
  have hqs : q + s ≤ g := hsize.1
  obtain ⟨z, w138866, hz⟩ := hP k V q s 𝒜 F P (w654338 0)
  have w636121 : 𝒜.v074912 (G (G g)) :=
    ⟨hsize.1.trans (h₁.trans h₂), fun i j => w211533 (h₁.trans h₂) (hsize.2 i j)⟩
  rcases hz _ w636121 with hex | hgen
  · exact Or.inl (w211533 h₄ hex)
  refine Or.inr fun w i w113067 j => ?_
  have : Nonempty (Fin s) := ⟨j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (P.v080867 (𝒜.t i j))
  have hinv : ∀ i, w854558 (G g) 𝒜.τ (𝒜.t i (φ i))⁻¹ := fun i =>
    (hS.1 (w328027 𝒜) g _ _ (hsize.2 i (φ i)) (hsize.2 i (φ i))).2.2.2.1
  have hcard : Fintype.card (Fin V.dim) ≤ G g := by
    simpa using (v815322 𝒜).trans (by omega : s ≤ g) |>.trans h₁
  obtain ⟨i₀, hi₀⟩ := hT (w328027 𝒜) (G g) Empty (Fin (q + 1)) Empty.elim (fun i => (𝒜.t i (φ i))⁻¹)
    ⟨hcard, by simp, fun l => l.elim⟩
    ⟨hcard, by simpa using (by have := j.2; omega : q + 1 ≤ g).trans h₁, hinv⟩
    (fun O hO => by
      obtain ⟨i, hi⟩ := w565809 hC 𝒜 O hO.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (𝒜.t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi _)
      calc (1 : _) = O.valuation (𝒜.t i (φ i) * (𝒜.t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (𝒜.ne_zero i (φ i)), map_one]
        _ = O.valuation (𝒜.t i (φ i)) * O.valuation (𝒜.t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (𝒜.t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    F z w hgen (fun i => i.elim)
  have hB : 1 ≤ w.bound (v038148 (G (G g))) := ((hL F).2.1 w _ 1).1
  have w107972 : z.val (𝒜.t i₀ (φ i₀))⁻¹ = (z.val (𝒜.t i₀ (φ i₀)))⁻¹ :=
    v122144 z (hgen _ (w211533 (h₁.trans h₂) (hsize.2 i₀ (φ i₀))))
      (hgen _ (w211533 h₂ (hinv i₀))) (𝒜.ne_zero i₀ (φ i₀))
  have hmax : w.norm (P.v080867 (𝒜.t i₀ (φ i₀))) ≤ w.bound (v038148 (G (G g))) := by
    obtain ⟨-, w492248, w201631, -⟩ := (hL F).1 w (P.v080867 (𝒜.t i₀ (φ i₀))) 0
    rw [w107972, w138866, w492248] at hi₀
    rcases w201631.eq_or_lt with h0 | hpos
    · rw [← h0]; exact zero_le_one.trans hB
    · rwa [← div_eq_mul_inv, one_le_div hpos] at hi₀
  exact (w113067.2 i₀ (w654338 i₀) _ hB (fun j => (hφ i₀ j).trans hmax) j).trans
    (w311359 hL w h₃)

end w439130.v875870
