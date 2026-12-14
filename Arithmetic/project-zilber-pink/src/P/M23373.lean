module

public import P.M75375
import P.M58993

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R]
def w056596 (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, v747052.v968609 𝒰 ι B ∧ w919496.v560712 A B < ε}

private theorem w168878 (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) :
    v747052.w088924 (M := M.tov747052) fun ι _ => M.w056596 𝒰 ι :=
  w594361 (v747052.w922635 𝒰)

theorem w705644 (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) : w520108 R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.w056596 𝒰 ι} :=
  (w168878 M 𝒰).w627219
def w655229 (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) : v747052.{u} R :=
  v747052.v376620 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.w056596 𝒰 ι})
    (w705644 M 𝒰)
theorem w433715 (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) :
    w433160 (w655229 M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  w607099 (w168878 M 𝒰)
theorem w967925 (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) : w788805
    (w924590.v376620 (w655229 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
      (w433715 M 𝒰)) :=
  w127237 (w168878 M 𝒰) fun _ _ => (w919496.w775922 _).subset
def gen (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) : w322504.{u} R := w322504.v376620
  (w924590.v376620 (w655229 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
    (w433715 M 𝒰))
  (w967925 M 𝒰)
def w831806 (M : w322504.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).tov747052.Hom M.tov747052 where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  w169061 _ _ := rfl
  w884161 _ _ := rfl
section Gen
variable {M : w322504.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem w602670 : w289513 (M.w831806 𝒰) := w214131 fun _ _ _ _ => rfl
theorem w684433 {A : M.Sub ι} (h : v747052.v968609 𝒰 ι A) : A ∈ M.w056596 𝒰 ι :=
  w919496.w897119 _ h
theorem w242669 : Set.range ((M.w831806 𝒰).app ι) = M.w056596 𝒰 ι := (w168878 M 𝒰).v789748
private theorem w438663 :
    ∀ U ∈ 𝒰, ∃ V ∈ (M.w831806 𝒰).app Unit ⁻¹' 𝒰, (M.w831806 𝒰).app Unit V = U := fun _ hU =>
  let ⟨V, hV⟩ := w242669.symm.subset (w684433 (.gen hU))
  ⟨V, show _ ∈ 𝒰 from hV ▸ hU, hV⟩
theorem w907047 : (M.gen 𝒰).w056596 ((M.w831806 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ := by
  refine Set.eq_univ_of_forall fun A ε hε => ?_
  obtain ⟨B, hB, hd⟩ := w242669.subset ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := (M.w831806 𝒰).w146985 w438663 hB
  exact ⟨B', hB', by rwa [← w602670.v560712]⟩
theorem w056596.v417229 : w919496.v510590 (M.w056596 𝒰 ι) ⊆ M.w056596 𝒰 ι := (w919496.w775922 _).subset

theorem w056596.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.w056596 𝒱 Unit) : M.w056596 𝒰 ι ⊆ M.w056596 𝒱 ι :=
  fun _ hA => w056596.v417229 fun ε hε =>
    let ⟨B, hB, hd⟩ := hA ε hε; ⟨B, (w168878 M 𝒱).w634233 h hB, hd⟩
theorem w056596.v987712 {N : w322504.{u} R} {φ : M.tov747052.Hom N.tov747052} (hφ : w289513 φ)
    {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.w056596 𝒱 Unit) {A : M.Sub ι}
    (hA : A ∈ M.w056596 𝒰 ι) : φ.app ι A ∈ N.w056596 𝒱 ι := by
  refine w056596.v417229 fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hA ε hε
  exact ⟨_, (w168878 N 𝒱).w634233 (Set.image_subset_iff.2 h)
    (φ.v333374 (𝒱 := φ.app Unit '' 𝒰) (fun U hU => .gen ⟨U, hU, rfl⟩) hB), by rwa [hφ.v560712]⟩
theorem w056596.w390879 {N : w322504.{u} R} {φ ψ : M.tov747052.Hom N.tov747052} (hφ : w289513 φ) (hψ : w289513 ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.w056596 𝒰 ι) :
    φ.app ι A = ψ.app ι A := by
  refine w919496.w015167 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (w919496.w678893 _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have := w919496.w654087 (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.v560712, φ.w559839 h hB, hψ.v560712, w919496.w640794 B A] at this
  linarith
theorem w925450 :
    Set.range (w842033 (M.w831806 𝒰) (w602670 Unit)) = {y | ∀ a, y.step a ∈ M.w056596 𝒰 Unit} := by
  have hk : w289513 (M.w831806 𝒰) := w602670
  ext y
  refine ⟨by rintro ⟨x, rfl⟩ a; exact w242669.subset ⟨_, rfl⟩, fun hy => ?_⟩
  let s : ℝ → (M.gen 𝒰).Sub Unit := fun a =>
    ⟨(y.step a).1, (v747052.w088924.v674953 (C := fun ι _ => M.w056596 𝒰 ι) (y.step a)).2 (hy a)⟩
  have w573381 : ∀ a, val (s a) = val (y.step a) := fun a => by
    rw [w230914, w230914, ← hk Unit (s a)]; rfl
  refine ⟨w560912.v376620 s
    { anti := fun a b hab => hk.v171196.1 (y.anti hab)
      left := fun a => hk.v109856 (by simp only [hk.w033042]; exact y.left a)
      top := hk.v109856 (by rw [hk.w962411, v747052.Hom.w922136]; exact y.top)
      bot := hk.v109856 (by rw [hk.w033042, v747052.Hom.w696044]; exact y.bot)
      w143785 := by simpa only [w573381] using y.w143785
      w394606 := by simpa only [w573381, w948958, hk.v296260] using y.w394606 }, rfl⟩
theorem w696799.w211147 {G : Type} [Group G] (a : w696799 G M)
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.w056596 𝒰 Unit) :
    ∃ b : w696799 G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.w831806 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.w831806 𝒰).app ι A) := by
  have hk : w289513 (M.w831806 𝒰) := w602670
  let φ : G → (M.gen 𝒰).tov747052.Hom (M.gen 𝒰).tov747052 := fun g =>
    (w168878 M 𝒰).lift ((a.hom g).comp (M.w831806 𝒰)) fun ι _ A =>
      w056596.v987712 (a.w880008 g) (h g) (w242669.subset ⟨A, rfl⟩)
  have hφ : ∀ g ι [Fintype ι] A,
      (M.w831806 𝒰).app ι ((φ g).app ι A) = (a.hom g).app ι ((M.w831806 𝒰).app ι A) :=
    fun _ _ _ _ => rfl
  exact ⟨⟨⟨φ, fun ι _ A => hk.v109856 (by rw [hφ, a.one]),
    fun g g' ι _ A => hk.v109856 (by rw [hφ, a.mul, hφ, hφ])⟩,
    fun g ι _ A => by rw [← hk ι ((φ g).app ι A), hφ, a.w553964, hk]⟩, hφ⟩
end Gen
theorem v134199 {T : Type} (M N : w322504.{u} R) (U : Option T → M.Sub Unit)
    (V : Option T → N.Sub Unit) (hU : U none = ⊤) (hV : V none = ⊤)
    (hgen : ∀ (ι : Type) [Fintype ι], M.w056596 (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun k => t k i) (U (a i))) =
      w553964 (M := N) (⨆ i, v747052.Sub.v345744 (fun k => t k i) (V (a i)))) :
    ∃ φ : M.tov747052.Hom N.tov747052, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), w553964 (M := N) (φ.app ι A) = w553964 A :=
  w876884 hU hV h hgen
theorem w405055 {M N : w322504.{u} R} {𝒰 : Set (M.Sub Unit)}
    (hgen : ∀ (ι : Type) [Fintype ι], M.w056596 𝒰 ι = Set.univ)
    {φ ψ : M.tov747052.Hom N.tov747052} (hφ : w289513 φ) (hψ : w289513 ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) : φ = ψ :=
  v747052.Hom.ext fun ι _ A => w056596.w390879 hφ hψ h (by rw [hgen]; exact Set.mem_univ A)
theorem w677320 {T G : Type} [Group G] [MulAction G T] (M : w322504.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.w056596 (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun k => t k i) ((a i).elim ⊤ U)) =
      w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : w696799 G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have w728969 : ∀ (ι : Type) [Fintype ι],
      M.w056596 (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.univ_subset_iff.1 <| hgen ι ▸
      w056596.mono (by rintro _ ⟨j, rfl⟩; exact w684433 (.gen ⟨some j, rfl⟩))
  choose φ w458117 w330347 using fun g : G =>
    v134199 M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j)) rfl rfl w728969
      (h g)
  have hU : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => w458117 g (some j)
  have e1 : φ 1 = v747052.Hom.v011996 M.tov747052 := w405055 hgen (w330347 1) (w289513.v011996 M)
    (by rintro _ ⟨j, rfl⟩; rw [hU, one_smul, v747052.Hom.v785965])
  have em : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    w405055 hgen (w330347 _) (w289513.comp (w330347 g') (w330347 g))
      (by rintro _ ⟨j, rfl⟩; rw [hU, v747052.Hom.v179357, hU, hU, mul_smul])
  exact ⟨⟨⟨φ, fun ι _ A => by rw [e1, v747052.Hom.v785965], fun g g' ι _ A => by
    rw [em, v747052.Hom.v179357]⟩, w330347⟩, hU⟩
end w322504

end w357961
