import P.M63646
import P.M95768

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.v747052
open Matrix Module w581521.L w581521.w063846
open w810138.F (w357546 w340002)
open w581521.w234091.w566471 (w154488 w772619)
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {y : w295602 D.n ℝ} {y' : w295602 D'.n ℝ}

theorem w797917 : D.w296332 y ↔ y ∈ D.X ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, w776185 D y (φ ∘ y) := and_congr_right fun h => by
  refine ⟨fun c φ => (w154488 h).1 (w860166.2 fun x a => Submodule.span_eq_bot.1 c _ ⟨x, a, _, w990276.1 (w958473 h).2.2 φ, rfl⟩),
    fun c => Submodule.span_eq_bot.2 ?_⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  have : D.v804134 y ≤ D.w481399 (D.v804134 y) := sInf_le ⟨fun z b w c => w860166.2 fun x a => by
    rw [v511422, w860166.1 b x a, w860166.1 c x a, w611040, zero_mulVec, mulVec_zero, add_zero], w990276.2 fun φ => (w154488 h).2 (c φ)⟩
  exact w860166.1 (this b) x a
theorem w771248 (h : w028215 e) : E.w296332 (v780494 e y y') ↔ D.w296332 y ∧ D'.w296332 y' := by
  simp only [w797917, h.2.1, w853860, w758935 h, forall_and]
  exact and_and_and_comm
theorem w183156 (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) (C : D.v410370) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) (h : D.w296332 y) (i j) :
    C.θ M y i / C.θ M y j ∈ w340002 := by
  have c : Countable w340002 := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ w340002) => mem_algebraicClosure_iff.1 a).to_subtype
  have a : _ ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 ((w109143 w340002 c).2.1 (C.θ M y i / C.θ M y j)
    (((w059456 D).1.image fun z => C.θ M z i / C.θ M z j).mono (by
      rintro _ ⟨σ, s, rfl⟩
      obtain ⟨a, b⟩ := C.ex M σ p d (s _ (mem_algebraicClosure_iff.2 (C.base M p d).2))
      obtain ⟨z, u, m, k⟩ := a y h.1
      exact ⟨z, (w858088 D C σ y z u m h).1, (w772619 (b _ _ _ m k).2.2 i j).trans (map_div₀ σ _ _).symm⟩)))
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at a
  obtain ⟨z, a⟩ := a
  exact a ▸ z.2
theorem w101571 (w497427 : F.w973823) (w811016 : F.w753698) (w059456 : F.w406020) {U : w508236 D.n} (o : D.w496948 U y) (c : D.w296332 y) :
    D.v460018 U y ⊆ closure {x ∈ D.v460018 U y | D.w296332 x} := by
  obtain ⟨a, b⟩ := (w811016 D U y).2 o
  rw [((w059456 D).2.1 y c.1).1 c] at b
  rw [((w497427 D U y o).2.1 _ (w115923 a) fun x s => ⟨s.1, v286093.w627527 le_sup_left s.2⟩).2 (by omega)]
  intro x s
  rw [← v286093.w898133 s.2]
  exact (w059456 D).2.2 _ x (((w811016 D _ y).1 a).1 x s)

theorem v117186 (w109143 : w810138.F.w410957) (w303567 : w810138.F.w513889) (w497427 : F.w973823) (w811016 : F.w753698) (w059456 : F.w406020) (w858088 : F.w600746) (ho : v568754.w444342) (base : w006228)
    (w095070 : w288750) (alg : w655437) (w824638 : w232284) (w159225 : w628073) : w356848 := by
  intro D D' E e h C C' M U α G y y₁ p d r g
  have t := (((w159225 D D' E e h).2.2 U α G g).2.2 y y₁).2 r
  have k := w824638 D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨s, θ, 𝒯, b⟩ := base E M p d
  have z := fun W => (w095070 E M _ θ 𝒯 p d b W).trans (k W)
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := alg E M _ θ 𝒯 p d b G _ t.1
  refine ⟨⟨(z _).1 a1, a2, fun Y Z i j => a3 Y Z ((z _).2 i) ((z _).2 j)⟩, fun c c' => (w303567 _ _ E.X _).2 _ _
    {x ∈ E.v460018 G (v780494 e y y₁) | E.w296332 x} (fun x a => v286093.w828154 _ _ a.1) (fun x a => ?_) fun f hf w085608 => ?_⟩
  · obtain ⟨x, x', rfl⟩ := w738141 e x
    obtain ⟨m, m'⟩ := (w771248 h).1 a.2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne x m.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ((C'.base M p d).1.model.ne x' m'.1)
    simp only [w810138.F.v343061, w829196, mul_div_mul_comm]
    exact ⟨fun q => mul_ne_zero hi hj (congrFun q (i, j)), fun _ _ =>
      mul_mem (w183156 w109143 w059456 w858088 C p d m _ _) (w183156 w109143 w059456 w858088 C' p d m' _ _)⟩
  · obtain ⟨⟨S, s1, s2⟩, o⟩ := (k {x ∈ E.X | f x = 0}).2 ⟨{f}, Set.singleton_subset_iff.2 hf, by simp⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact (o.subset ⟨γ, a, x, s2.symm.subset ⟨b.1, fun q hq => Set.EqOn.of_subset_closure (g := fun _ => 0)
      (fun w m => (s2.subset ⟨m.1.1, w085608 w m⟩).2 q hq) (((ho E).2.1 q (s1 hq).1).1.mono fun _ => And.left) continuousOn_const
      (fun _ => And.left) (w101571 w497427 w811016 w059456 t.1 ((w771248 h).2 ⟨c, c'⟩)) b⟩, rfl⟩).2

end w581521.w234091.v747052
