import P.M70629
import P.M97992
import P.M47473
import P.M48058
import P.M34576
import P.M80325

set_option autoImplicit false
noncomputable section
namespace w399838.M.w778720
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.v169275 Matrix w399838.K w399838.w060607 w581521.w882884.w915899
open w933418 (w940399 v261831 w277309 v159054)
open scoped Classical

theorem w756867 {s : Sc} {n b i : ℕ} (w : List (w427199 n ℚ)) (h : ∀ α ∈ w, w599178 b α) [K.w219439 s n i] [K.w219439 s b i] [K.w219439 s w.length i] : w599178 (s.v836415 (i + 7)) w.prod := by
  let A : w427199 n ℚ → w427199 n ℤ := fun α => if w599178 b α then of fun x y => ((b.factorial : ℚ) * α x y).num else 0
  have a : ∀ α, w599178 b α → w277309 (A α) = (b.factorial : ℚ) • α := fun α u => Matrix.ext fun x y => by
    simp only [A, if_pos u]
    exact Rat.coe_int_num_of_den_eq_one (w262743 (u x y))
  have c := W.w433810 (A := A) (H := b.factorial * (b + 1)) (fun α x y => by
    by_cases u : w599178 b α
    · have e : (A α x y : ℚ) = b.factorial * α x y := congrFun (congrFun (a α u) x) y
      have := (v783589.w085240 b _ (w718058 (u x y))).1
      rw [Complex.norm_ratCast] at this
      have : |α x y| ≤ b + 1 := by exact_mod_cast this
      have : |(A α x y : ℚ)| ≤ b.factorial * (b + 1) := by rw [e, abs_mul, Nat.abs_cast]; gcongr
      exact_mod_cast this
    · simp only [A, if_neg u]
      exact abs_zero.trans_le (by positivity)) w
  have e : ∀ w : List (w427199 n ℚ), (∀ α ∈ w, w599178 b α) → w277309 (w.map A).prod = ((b.factorial ^ w.length : ℕ) : ℚ) • w.prod := fun w h => by
    induction w with
    | nil => simpa using w086039
    | cons α w k =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, w418333, a α (h α List.mem_cons_self), k fun β u => h β (List.mem_cons_of_mem _ u),
        smul_mul_smul_comm, List.length_cons, pow_succ', Nat.cast_mul]
  intro x y
  have q : w.prod x y = ((w.map A).prod x y : ℚ) * (((b.factorial ^ w.length : ℕ) : ℤ) : ℚ)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (by positivity)).2 ((mul_comm _ _).trans (congrFun (congrFun (e w h) x) y).symm)
  have t := K.P.v224196 (k := 2) (s.w774495 (i + 6))
  rw [q]
  refine w758391 (w722621 (w511838 ((c x y).trans ?_) (by omega)) (w128281 (w511838 ?_ (by omega))) t) (s.v512875 _ 4)
  · exact_mod_cast K.o097893 s ((n * (b.factorial * (b + 1)) + 1) ^ w.length) (i + 6)
  · exact (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (K.o097893 s _ (i + 6)))

theorem w018580 (w207706 : w234091.w931733) (w072722 : w243304.w909851) (w807418 : w018011) {F : ℕ → ℕ} {S : w911996} (G : w265480 F) (ch : w744794 F) (w099518 : w342847 F S) (w331580 : w453791 F) (tor : w804198 F)
    (w710985 : w375998 F) (w684822 : w349446 F) (w293067 : w883958 F) : w978167 (w733626 F) S := by
  intro D M T o m R z 𝔱 ρ w398963
  obtain ⟨sd, -, lv, ms, -⟩ := z.sz
  have B := sd.1
  have := G.v157470 B
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨x, w322294, xs⟩ := (w099518 R T D D o 1 M m z).2 _ (w072722 D _ 𝔱 w398963.1.1).1 sd.2.2
  rw [w221738] at w322294
  refine ⟨x, w322294, w220291.up xs (G.w382937 1), fun d w214359 f fx dg h => ?_⟩
  obtain ⟨r, w, hr, -, w371417, t, u⟩ := w453791.ex w331580 (w531484 (tor D _ 𝔱 M R (w452652.w774495 w398963 sd) lv.1 lv.2.2) (w378871 (w710985 D 𝔱 ρ M R sd w398963 lv))) (F R)
  choose δ t using fun σ => t _ (w030224.X.w217843 ρ σ)
  replace u : ∀ σ, δ σ ∈ ρ.H w.V r M σ := fun σ => by
    simpa using (u σ).2 w.lt 1 1 1 (δ σ) (Nat.coprime_one_left r) (w089934 one_pos) (mul_one 1) (.one_left _) (by simpa using t σ)
  have w499190 : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.w499190 M, o.mat g = w277309 γ.1 := fun g => by simpa using z.is.w499190 g
  have w136914 : ∀ g, o.mat g⁻¹ * o.mat g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let E := {g | Commute (o.mat g) (w277309 ρ.ω) ∧ w599178 (F (F (F (F R)))) (o.mat g) ∧ w599178 (F (F (F (F R)))) (o.mat g⁻¹)}
  have e1 : ∀ g, Commute (o.mat g) (w277309 ρ.ω) → w599178 (F (F (F R))) (o.mat g) → g ∈ E := fun g c q =>
    ⟨c, w999189 q, G.w543616 q (w136914 g) ((Fintype.card_fin _).trans_le (by omega))⟩
  have e2 : ∀ γ ∈ D.w499190 M, w421579 (F R) γ → ∀ g, o.mat g = w277309 γ.1 → g ∈ E ∩ m.Γ := fun γ a c g e => ⟨e1 g (e ▸ (w418333 ..).symm.trans
    ((congrArg w277309 (w489657 w207706 lv.2.1 a ρ.w481399.2.1)).trans (w418333 ..))) (e ▸ w999189 fun i j => w511838 (c i j).1 (by omega)), (w499190 g).2 ⟨γ, a, e⟩⟩
  have l : m.Γ ≤ .closure (E ∩ m.Γ) := fun g a => by
    obtain ⟨γ, a, e⟩ := (w499190 g).1 a
    obtain ⟨g', a', e'⟩ : ∃ g' ∈ Subgroup.closure (E ∩ m.Γ), o.mat g' = w277309 γ.1 := by
      have := ((w293067 D R sd).2.2 M lv.1 lv.2.2).1 a
      clear a e
      induction this using Subgroup.closure_induction with
      | mem γ a => exact ((o.inj.2 _).2 ⟨1, v169275.P.w316940 a.1⟩).imp fun g e => ⟨Subgroup.subset_closure (e2 γ a.1 a.2 g e), e⟩
      | one => exact ⟨1, one_mem _, (map_one _).trans w086039.symm⟩
      | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2, ← w418333]; rfl⟩
      | inv γ _ p => exact p.elim fun a p => ⟨_, inv_mem p.1, left_inv_eq_right_inv (p.2 ▸ w136914 a) (by rw [← w418333, γ.mul_inv, w086039])⟩
    exact o.inj.1 (e'.trans e.symm) ▸ a'
  have z' := w231743.up z (R' := F (F (F (F R))))
  have k := ch T m (F (F (F (F (F R))))) (v132643.up ms.1) E x (w220291.v343061 xs) (e2 1 (one_mem _) (fun i j => by
      simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp; omega) 1 ((map_one _).trans w086039.symm)).1
    (fun g a => ⟨⟨(Commute.units_inv_left (u := o.mat.toHomUnits g) a.1 :), a.2.2, (inv_inv g).symm ▸ a.2.1⟩,
      (w099518 _ T D D o 1 M m z').1 D 1 M m g _ z' a.2.1 (by simp)⟩) l d (by omega) f fx dg fun w a c => h _ (by
      have : K.w219439 (w601798 G B) D.n 6 := ⟨nR.trans ((w601798 G B).up (i := 0))⟩
      have : K.w219439 (w601798 G B) (F (F (F (F R)))) 6 := ⟨(w601798 G B).up (i := 4)⟩
      have : K.w219439 (w601798 G B) (w.map o.mat).length 6 := ⟨(List.length_map _).trans_le a⟩
      rw [map_list_prod]
      exact w999189 (w756867 (s := w601798 G B) _ (List.forall_mem_map.2 fun g e => (c g e).2.1)) (G.w382937 13)) (by
      rw [map_list_prod]
      exact Commute.list_prod_left _ _ (List.forall_mem_map.2 fun g e => (c g e).1))
  have v : ∀ y, T.ev y f = 0 ↔ T.ev (o.sec (o.pr y)) f = 0 := fun y => by
    obtain ⟨s, e⟩ := w674619.w200352 o y
    conv_lhs => rw [e, w674619.v201174 dg, mul_eq_zero, or_iff_right (pow_ne_zero _ s.ne_zero)]
  refine w766155 fun y => (v y).2 (w807418 D 𝔱 ρ M r w δ _ w398963.1 lv.1 lv.2.1 hr t (w674619.w810144 o dg) (fun τ a γ c => ?_) _ (w674619.w719578 o y))
  obtain ⟨g, a', rfl⟩ : ∃ g ∈ Subgroup.closure E, o.mat g = τ := by
    induction a using Submonoid.closure_induction with
    | mem _ a =>
      obtain ⟨σ, rfl⟩ := a
      obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨r, (u σ).1⟩
      refine ⟨g, Subgroup.subset_closure (e1 g ?_ ?_), e⟩ <;> rw [e]
      exacts [(u σ).2.2.1, w684822 D _ 𝔱 (F (F R)) r w M _ _ (w269095.up (w452652.w774495 w398963 sd)) hr w371417 (u σ).1 (t σ)]
    | one => exact ⟨1, one_mem _, map_one _⟩
    | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2]⟩
  obtain ⟨g', e⟩ := (o.inj.2 _).2 ⟨1, v169275.P.w316940 c⟩
  have := (v _).1 (k _ (mul_mem a' (Subgroup.closure_mono Set.inter_subset_left (l ((w499190 g').2 ⟨γ, c, e⟩)))))
  rwa [mul_smul, o.eqv, o.eqv, w322294, e, w887630] at this

end w399838.M.w778720
