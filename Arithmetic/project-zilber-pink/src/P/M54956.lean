import P.M96979
import P.M12715
import P.M99357
import P.M58583

set_option autoImplicit false
noncomputable section
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
variable {D : w063846} {C : D.v410370} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : v167553 C m} {x : w295602 D.n ℝ} {c₀ : Fin (C.r 3)} {g : w207321}
  {Λ : w046264 C ζ m₀ l Y'} {R : w682678 D g}

theorem v381367 (C : D.v410370) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem w285406 (γ : D.w499190 3) (h : x ∈ D.X) : v089970 γ.1 x ∈ D.X := v286093.w688049 (((L.w229411 D 3).1 _).1 γ.2).1 h
theorem w810182 (γ : D.w499190 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) :
    C.θ 3 (v089970 γ.1 x) c₀ ≠ 0 ∧ v343061 (C.θ 3) c₀ (v089970 γ.1 x) = v343061 (C.θ 3) c₀ x := by
  obtain ⟨s, s0, e⟩ := ((v381367 C).sep x h _ (w285406 γ h)).2 ⟨γ, γ.2, rfl⟩
  exact ⟨e ▸ mul_ne_zero s0 h0, funext fun c => by rw [v343061, e]; exact mul_div_mul_left _ _ s0⟩
theorem w489201 {y : w295602 D.n ℝ} (h : x ∈ D.X) (h' : y ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) (h1 : C.θ 3 y c₀ ≠ 0)
    (e : v343061 (C.θ 3) c₀ x = v343061 (C.θ 3) c₀ y) : ∃ γ : D.w499190 3, y = v089970 γ.1 x :=
  let ⟨γ, a, b⟩ := ((v381367 C).sep x h y h').1 ⟨_, div_ne_zero h1 h0, funext fun c =>
    ((div_eq_iff h1).1 (congrFun e c).symm).trans (by rw [v343061, Pi.smul_apply, smul_eq_mul]; ring)⟩
  ⟨⟨γ, a⟩, b⟩
theorem w871921 (γ : D.w499190 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) : Λ.U c₀ (v089970 γ.1 x) = Λ.w731930 (Λ.ι γ)⁻¹ (Λ.U c₀ x) :=
  funext fun a => (div_eq_div_iff (pow_ne_zero _ (w810182 γ h h0).1) (pow_ne_zero _ h0)).2 (by
    simpa using Λ.w754151 γ x h a.1 ((Λ.ι γ)⁻¹.1 a.2) c₀)

theorem w031609 {E F : Type} [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) :
    (∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧ ∀ U : Bool → Λ.A → E,
      (∀ g, v667774 Λ U (O.comap ι) g ↔ v667774 Λ (fun j => ι ∘ U j) O g) ∧
      ∀ v v' (ξ : Fin m → E) t, v747052 Λ v v' ξ U (O.comap ι) t ↔ v747052 Λ v v' (ι ∘ ξ) (fun j => ι ∘ U j) O t := by
  have w456038 : ∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1 := fun z => (Valuation.isEquiv_of_val_le_one
    (v' := O.valuation.comap ι) fun x => ((O.comap ι).valuation_le_one_iff x).trans
      (O.valuation_le_one_iff (ι x)).symm).lt_one_iff_lt_one
  have w475049 : ∀ (U : Bool → Λ.A → E) g, v667774 Λ U (O.comap ι) g ↔ v667774 Λ (fun j => ι ∘ U j) O g := fun U g =>
    forall_congr' fun a => (w456038 _).trans (by rw [map_sub]; rfl)
  refine ⟨w456038, fun U => ⟨w475049 U, fun v v' ξ t => ?_⟩⟩
  have w303567 : ∀ (W : Λ.A → E) (P : MvPolynomial _ ℤ), aeval (Sum.elim (ι ∘ ξ) (ι ∘ W)) P = ι (aeval (Sum.elim ξ W) P) :=
    fun W P => by rw [← Sum.comp_elim]; exact (comp_aeval_apply _ ι.toIntAlgHom P).symm
  cases t
  · refine forall_congr' fun g => imp_congr_left (forall₂_congr fun P Q => ?_)
    rw [show Λ.w731930 g (ι ∘ U false) = ι ∘ Λ.w731930 g (U false) from rfl]
    simp only [w303567, w456038, ← map_div₀, ← map_sub, map_eq_zero, ValuationSubring.mem_comap]
  exact exists_congr fun g => and_congr_left' (w475049 U g)

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (w355979 g n m)} {Γ : Subgroup (w467740 g)} (h : w310941 I ζ T ξ Y J R S Γ) {p : w355979 g n m}
include h
theorem w050144 {Z : ℕ} (l : Y ≤ Z) : w310941 I ζ T ξ Z J R S Γ :=
  have e : (Y : ℝ) ≤ Z := Nat.cast_le.2 l
  { h with
    nd := ⟨h.nd.1, ⟨h.nd.2.1.1.trans e, h.nd.2.1.2.trans (Real.exp_le_exp.2 e)⟩, h.nd.2.2.trans l⟩
    w511153 := ⟨h.w511153.1, h.w511153.2.1, fun w => (h.w511153.2.2.1 w).imp fun _ => And.imp_left (·.trans e), h.w511153.2.2.2⟩ }
theorem w131378 (a : p ∈ S) : p.2.1 ∈ g.X := (h.w511153.1.mem p a).2 1 Γ.one_mem
theorem w951645 (a : p ∈ S) (γ : w467740 g) (j : Bool) :
    Λ.U I.c₀ (R.pt j (w177209 γ p.2.1)) = Λ.w731930 (Λ.ι (R.ρ j γ))⁻¹ (Λ.U I.c₀ (R.pt j p.2.1)) := by
  rw [(R.mem j _ (w131378 h a)).2]
  exact w871921 _ ((h.w715738 p a).1.2 j).1 ((h.w715738 p a).1.2 j).2.1

end w581521.H.E
