module

public import P.M71159
public import P.M93497

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.w289466
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w284534 {M : w924590.{u} R} {A A' B B' : M.tov747052.Sub ι} (hA : M.rel A A' = 0)
    (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (w668624 M A A' B).trans (add_le_add le_rfl (w668624 M A' B' B))

def congr (M : w924590.{u} R) : M.tov747052.v341837 where
  le A B := M.rel A B = 0
  of_le := fun h => M.w644840 h
  trans {_ _ A B C} h h' := nonpos_iff_eq_zero.1
    ((w284534 (A := A) (A' := B) (B := C) h (M.w644840 le_rfl)).trans_eq h')
  inf C h := nonpos_iff_eq_zero.1 ((w800780 M _ _ C).trans_eq h)
  sup C h := nonpos_iff_eq_zero.1 ((w650781 M _ _ C).trans_eq h)
  map t _ _ h := nonpos_iff_eq_zero.1 ((w112482 M t _ _).trans_eq h)
  comap t _ _ h := nonpos_iff_eq_zero.1 ((w623030 M t _ _).trans_eq h)

theorem w216948 {M : w924590.{u} R} {N : v747052.{u} R} (φ : M.tov747052.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : w433160 N r := by
  constructor
  · intro ι _ X Y hXY
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← inf_eq_left.2 hXY, ← InfHomClass.map_inf, hr]
    exact M.w644840 inf_le_right
  · intro ι _ X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← InfHomClass.map_inf, hr, hr, M.w961613]
  · intro ι _ X Y Z w655231 hYX
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := And.intro (hs ι X) (And.intro (hs ι Y) (hs ι Z))
    rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf w655231 (w655231.trans hYX))]
    rw [← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
    exact M.rel_add inf_le_right inf_le_right
  · intro ι κ _ _ t X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs κ Y)
    rw [← v747052.Hom.w169061, ← SupHomClass.map_sup, ← v747052.Hom.w884161, hr, hr, M.rel_map]

private theorem w803091 {α β F : Type*} [Lattice α] [Lattice β] [FunLike F α β]
    [SupHomClass F α β] {f : F} (hf : Function.Surjective f) {A : ℕ → β} (hA : Monotone A) :
    ∃ a : ℕ → α, Monotone a ∧ ∀ n, f (a n) = A n :=
  ⟨partialSups (Function.surjInv hf ∘ A), (partialSups _).monotone, fun n => by
    rw [← map_partialSups]; simpa [Function.surjInv_eq] using congrFun hA.partialSups_eq n⟩

theorem w148129 {M N : w924590.{u} R} (hM : M.v875870) (φ : M.tov747052.Hom N.tov747052)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.v875870 := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨a, ha, w772803⟩ := w803091 (hs ι) hA
    obtain rfl := funext w772803
    obtain ⟨B, h₁, h₂⟩ := hM.up a ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩
  · intro ι _ A hA hb
    obtain ⟨a, ha, w772803⟩ := w803091 (α := (M.tov747052.Sub ι)ᵒᵈ)
      (β := (N.tov747052.Sub ι)ᵒᵈ) (f := InfHom.dual ⟨φ.app ι, map_inf _⟩) (hs ι ·) hA.dual_right
    obtain rfl : A = fun n => φ.app ι (OrderDual.ofDual (a n)) := funext fun n => (w772803 n).symm
    obtain ⟨B, h₁, h₂⟩ := hM.down (fun n => OrderDual.ofDual (a n)) ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩

theorem w188710 (M : w924590.{u} R) (h : M.v875870) :
    ∃ (N : w961244.{u} R) (φ : M.tov747052.Hom N.tov747052),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.tov747052.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hφ⟩ := v747052.w518880 M.tov747052 (w289466.congr M)
  have key : ∀ {ι} [Fintype ι] {X Y : M.tov747052.Sub ι}, φ.app ι X = φ.app ι Y → M.rel X Y = 0 :=
    fun e => (hφ _ _ _).1 e.le
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y =>
    M.rel (Function.surjInv (hs _) X) (Function.surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.tov747052.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := Function.surjInv_eq (hs ι)
    exact le_antisymm (w284534 (key (e _)) (key (e _).symm))
      (w284534 (key (e _).symm) (key (e _)))
  let P : w924590.{u} R := w924590.v376620 N r (w216948 φ hs hr)
  refine ⟨{ tow924590 := P, strict := ?_, complete := w148129 (N := P) h φ hs hr },
    φ, hs, hr⟩
  intro ι _ X Y hXY
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
  exact (hφ ι a b).2 ((hr ι a b).symm.trans hXY)

section Extend
variable {M : v747052.{u} R} {N : w924590.{u} R} {P : w961244.{u} R} {φ : M.Hom N.tov747052} {ψ : M.Hom P.tov747052}
  {c : ℝ≥0}

theorem w351787 (hφ : ∀ B : N.tov747052.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (B : N.tov747052.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  choose A hA using fun n : ℕ => hφ B (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  exact ⟨A, tendsto_iff_edist_tendsto_0.2 <|
    tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (hA n).le⟩

theorem v132062 {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0)
    (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) :=
  ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)

private theorem w549833
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    (A B : M.Sub ι) : edist (ψ.app ι A) (ψ.app ι B) = c * edist (φ.app ι A) (φ.app ι B) := by
  rw [w162252, w162252, h, h, mul_add]

theorem w224814
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.tov747052.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.tov747052.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, hA₀⟩ := hB
  obtain ⟨b, hb, hb₀⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 hA₀.cauchySeq
  have hc : CauchySeq fun n => ψ.app ι (A₀ n) := EMetric.cauchySeq_iff_le_tendsto_0.2
    ⟨fun k => (c : ℝ≥0∞) * b k, fun n m k hn hm =>
      (w549833 h _ _).trans_le (mul_le_mul_right (hb n m k hn hm) _),
      by simpa using w289466.v132062 c hb₀⟩
  obtain ⟨C, hC⟩ := w645728 P.complete hc
  refine ⟨C, fun A hA => ?_⟩
  have h₁ := (w289466.v132062 c (hA.edist hA₀)).add (tendsto_iff_edist_tendsto_0.1 hC)
  rw [edist_self, mul_zero, zero_add] at h₁
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' h₁ fun n => ?_)
  rw [← w549833 h]
  exact edist_triangle _ _ _

theorem v230108
    (hφ : ∀ ι [Fintype ι] (B : N.tov747052.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.tov747052.Hom P.tov747052, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  choose a ha using fun ι [Fintype ι] (B : N.tov747052.Sub ι) => w351787 (hφ ι) B
  choose F hF using fun ι [Fintype ι] (B : N.tov747052.Sub ι) => w224814 (h ι) ⟨_, ha ι B⟩
  have w830778 (ι) [Fintype ι] (A : M.Sub ι) : F ι (φ.app ι A) = ψ.app ι A :=
    w221543 (hF ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.tov747052.Hom P.tov747052 :=
    { app := fun ι _ =>
        { toFun := F ι
          map_sup' := fun X Y => w221543 (hF ι _ (fun n => a ι X n ⊔ a ι Y n)
            (by simpa only [SupHomClass.map_sup] using v235571 (ha ι X) (ha ι Y)))
            (by simpa only [SupHomClass.map_sup] using
              v235571 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_inf' := fun X Y => w221543 (hF ι _ (fun n => a ι X n ⊓ a ι Y n)
            (by simpa only [InfHomClass.map_inf] using v691101 (ha ι X) (ha ι Y)))
            (by simpa only [InfHomClass.map_inf] using
              v691101 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_top' := by simpa using w830778 ι ⊤
          map_bot' := by simpa using w830778 ι ⊥ }
      w169061 := fun t X => w221543 (hF _ _ (fun n => (a _ X n).map t)
        (by simpa only [v747052.Hom.w169061] using v118089 t (ha _ X)))
        (by simp only [v747052.Hom.w169061]; exact v118089 t (hF _ _ _ (ha _ X)))
      w884161 := fun t Y => w221543 (hF _ _ (fun n => (a _ Y n).v663963 t)
        (by simpa only [v747052.Hom.w884161] using v349799 t (ha _ Y)))
        (by simp only [v747052.Hom.w884161]; exact v349799 t (hF _ _ _ (ha _ Y))) }
  refine ⟨χ, ⟨w830778, fun ι _ X Y => tendsto_nhds_unique
    (w670453 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y))) ?_⟩, ?_⟩
  · simpa only [h] using w289466.v132062 c (w670453 (ha ι X) (ha ι Y))
  rintro χ' ⟨hχ, w712017⟩
  refine v747052.Hom.ext fun ι _ X => w221543 ?_ (hF ι _ _ (ha ι X))
  have hL : LipschitzWith c (χ'.app ι) := fun A B => by rw [w162252, w162252, w712017, w712017, mul_add]
  simpa only [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha ι X)
end Extend

end w357961.w289466
