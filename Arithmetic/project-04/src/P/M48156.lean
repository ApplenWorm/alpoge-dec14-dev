module
public import P.M72557
public import P.M83746
public import P.M14027

@[expose] public section

noncomputable section
namespace w439130.v875870.w293026
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.w056610

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

def frames (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Set (Fin P.n → P.K) :=
  {u | (∀ i, w854558 g (P.x ∘ T) (u i)) ∧ P.w965591 u ≠ 0}

private theorem w329996 (hP : w260337 g P T) : P.n ≤ g + 1 := by
  have hT : Function.Injective T := Function.Injective.of_comp hP.2.1.injective
  have h := Fintype.card_le_of_injective T hT
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem w401120 {F : Type} [Field F] (z : v294081 P.K F) {a : P.K} (ha : a ∈ z.A)
    (hai : a⁻¹ ∈ z.A) (h : a ≠ 0) : z.val a ≠ 0 := by
  intro h0
  have h1 : z.val (1 : P.K) = 1 := by
    rw [w637777.w557432 z z.A.one_mem]
    exact map_one z.φ
  have hm := w637777.v939105 z ha hai
  rw [mul_inv_cancel₀ h, h1, h0, zero_mul] at hm
  exact one_ne_zero hm

theorem w578783 (hG : w767388 G) (hC : w242247 G) (hP : w260337 g P T) :
    (frames g P T).Finite ∧ (frames g P T).ncard ≤ G (g + 1) ^ (g + 1) := by
  classical
  have hn := w329996 hP
  have w341536 : {f : P.K | w854558 (g + 1) (P.x ∘ T) f}.Finite ∧
      {f : P.K | w854558 (g + 1) (P.x ∘ T) f}.ncard ≤ G (g + 1) :=
    hC (w142954.w198646 P T hP.2.1) (g + 1)
      (by change Fintype.card (Fin P.n) ≤ g + 1; rw [Fintype.card_fin]; exact hn)
  obtain ⟨hfin, hcard⟩ := w341536
  have hsub : frames g P T ⊆ (Fintype.piFinset fun _ : Fin P.n => hfin.toFinset : Set (Fin P.n → P.K)) := by
    intro u hu
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Set.Finite.mem_toFinset]
    exact w637777.w968506 (Nat.le_succ g) (hu.1 i)
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htc : hfin.toFinset.card ≤ G (g + 1) := by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have hpos : 0 < G (g + 1) := lt_of_lt_of_le (by omega) (w637777.w188650 hG (g + 1))
  exact (Nat.pow_le_pow_left htc _).trans (Nat.pow_le_pow_right hpos hn)

theorem w170854 (hS : v074912.v602443 G) (hP : w260337 g P T) {f : P.K}
    (hf : w854558 g (P.x ∘ T) f) : w913216 (G (g + 1)) P.x f := by
  have hn := w329996 hP
  have hM := hP.1
  refine hS.2.2.2.2.1 (w142954.w198646 P T hP.2.1) (g + 1) (Fin (P.M + 1)) P.x f
    ⟨?_, ?_, fun l => w637777.w968506 (Nat.le_succ g) (hP.2.2.1 l)⟩
    (w637777.w968506 (Nat.le_succ g) hf) ?_
  · change Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]
    exact hn
  · rw [Fintype.card_fin]
    omega
  · change f ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.w501751]
    exact IntermediateField.mem_top

theorem w309215 (hG : w767388 G) (hS : v074912.v602443 G) (hP : w260337 g P T) (hD : w798481.w360299 P T)
    {u : Fin P.n → P.K} (hu : u ∈ frames g P T) {F : Type} [Field F] (z : v294081 P.K F)
    (hz : w845992 (G^[7] (g + 1)) (P.x ∘ T) z) : (∀ i, z.val (u i) ≠ 0) ∧ z.val (P.w965591 u) ≠ 0 := by
  have hg : g ≤ G (g + 1) := by have := w637777.w188650 hG (g + 1); omega
  have hu' : ∀ l, w913216 (G (g + 1)) P.x (u l) := fun l => w170854 hS hP (hu.1 l)
  have w270241 := w142954.w032657 hG hS (w637777.w864752 hg hP) hD u hu'
  have w579418 : ∀ l, u l ≠ 0 := by
    intro l hl
    apply hu.2
    refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
    simp [hl]
  refine ⟨fun l => w401120 z (hz _ (w270241.2.2.1 l).1) (hz _ (w270241.2.2.1 l).2) (w579418 l), ?_⟩
  have hj := w270241.2.2.2.1 id id
  rw [Function.comp_id] at hj
  exact w401120 z (hz _ hj.1) (hz _ hj.2.1) hu.2

end w439130.v875870.w293026
