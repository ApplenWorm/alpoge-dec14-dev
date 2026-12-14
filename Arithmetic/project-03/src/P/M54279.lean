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

def congr (M : w924590.{u} R) : M.tov747052.v341837 where
  le A B := M.rel A B = 0
  of_le := M.w644840
  trans {_ _ A B C} h h' := le_zero_iff.1 ((w668624 M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((w800780 M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((w650781 M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((w112482 M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((w623030 M t _ _).trans h.le)

theorem w284534 {M : w924590.{u} R} {A A' B B' : M.tov747052.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (w668624 M A A' B).trans (add_le_add le_rfl (w668624 M A' B' B))

theorem w216948 {M : w924590.{u} R} {N : v747052.{u} R} (φ : M.tov747052.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : w433160 N r where
  w644840 {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.w102243, hr, M.w644840 inf_le_right]
  w961613 {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.w102243, hr, hr, M.w961613]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.w102243, ← φ.w102243, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.w169061, ← φ.w107827, ← φ.w884161, hr, hr, M.rel_map]

theorem w148129 {M N : w924590.{u} R} (hM : M.v875870) (φ : M.tov747052.Hom N.tov747052)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.v875870 :=
  w706256 fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := w645728 hM (A := A) (by simpa only [v293805, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [w373976, ← hA, hr] using hB⟩

theorem w188710 (M : w924590.{u} R) (h : M.v875870) : ∃ (N : w961244.{u} R) (φ : M.tov747052.Hom N.tov747052),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.tov747052.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.tov747052.w518880 (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.tov747052.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (w284534 ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (w284534 ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : w924590.{u} R := .v376620 N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (w216948 φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, w148129 (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : v747052.{u} R} {N : w924590.{u} R} {P : w961244.{u} R} {φ : M.Hom N.tov747052} {ψ : M.Hom P.tov747052} {c : ℝ≥0}

theorem w351787 (hφ : ∀ B : N.tov747052.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.tov747052.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem v132062 {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem w224814 (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.tov747052.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.tov747052.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have w257306 : CauchySeq fun n => ψ.app ι (A₀ n) := v293805.2 fun ε hε => by
    have lim := v132062 c (w670453 (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [w616425, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := w645728 P.complete w257306
  refine ⟨C, fun A hA => w373976.2 ?_⟩
  have w305471 : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, w162252, h, ← mul_add, w616425, add_zero, mul_zero] using v132062 c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [w162252] using w305471.add (w373976.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem v230108 (hφ : ∀ ι [Fintype ι] (B : N.tov747052.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.tov747052.Hom P.tov747052, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => w351787 (hφ ι)
  choose f hf using fun ι [Fintype ι] B => w224814 (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    w221543 (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.tov747052.Hom P.tov747052 :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine w221543 (hf ι _ (fun n => A n ⊔ B n) (by simpa using v235571 hA hB)) ?_
            simpa using v235571 (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine w221543 (hf ι _ (fun n => A n ⊓ B n) (by simpa using v691101 hA hB)) ?_
            simpa using v691101 (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      w169061 {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine w221543 (hf κ _ (fun n => (A n).map t) (by simpa only [φ.w169061] using v118089 t hA)) ?_
        simp only [ψ.w169061]
        exact v118089 t (hf ι X A hA)
      w884161 {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine w221543 (hf ι _ (fun n => (A n).v663963 t)
          (by simpa only [φ.w884161] using v349799 t hA)) ?_
        simp only [ψ.w884161]
        exact v349799 t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => v747052.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (w670453 (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using v132062 c (w670453 hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine w221543 ?_ (hf ι X A hA)
    simpa only [w373976, ← ext', scale, ← mul_add, mul_zero] using v132062 c (w373976.1 hA)
end Extend

end w357961.w289466
