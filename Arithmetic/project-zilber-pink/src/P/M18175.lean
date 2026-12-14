import P.M44951
import P.M02920
import P.M43852

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w399838.w424436.w946992
open w581521 Matrix w581521.LT w581521.LT.A w581521.L Complex Submodule w581521.w933418.w959494 w581521.w243304.w830886
variable {F G : Sc} {R : ℕ} {D : w063846} {c : w295602 D.n ℝ} {𝔱 U : w508236 D.n}

theorem w808087 (g : w265480 F) (r : w766331 F) (sc : w245322 F) (sl : w812906 R D.L) (st : w496833 R 𝔱) (o : v169275.One D 𝔱) :
    ∃ ρ : v169275.w816339 D 𝔱, ∀ i, w734571 (F (F R)) (ρ.e i) := by
  obtain ⟨ρ⟩ := v169275.w919685 D 𝔱 o
  have a := o.1.2.1
  have t1 : ∀ h ∈ v015092 𝔱, ∀ j, ρ.e.repr h j ≠ 0 → j.2 = 1 := fun h m j d => by
    have := w210605 ρ.e (f := B D.L (ρ.e (j.1, 1))) (ρ.wt j.1) (l := 0) ((w261691 a (ρ.tor _) m).trans (zero_smul _ _).symm) d
    rw [if_pos rfl, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this.symm)
  have t2 : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ w734571 (F (F R)) (s • ρ.e i) ∧ (i.2 = 1 → s = 1) := by
    rintro ⟨σ, k⟩
    obtain rfl | n := eq_or_ne k 1
    · have := sc D R 𝔱 sl st (w102254 a).ge _ (smul_mem _ I (ρ.tor σ)) (by
        rw [w758509, smul_pow, I_pow_three, neg_smul]
        refine congrArg (-(I • ·)) (w517646 ρ.e fun i => ?_)
        rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        simp only [ρ.wt, mulVec_smul, smul_smul]
        refine congrArg (· • _) ?_
        obtain ⟨τ, k⟩ := i
        split_ifs
        · fin_cases k <;> norm_num
        · simp)
      refine ⟨1, one_ne_zero, fun j => ?_, fun _ => rfl⟩
      have u := w063907 g (w774495 g sl.1) (K.P.w962425 (z := -I) (w774495 g sl.1) 1 (by omega)
        (by rw [Nat.cast_one, one_mul, Even.neg_pow (by decide), I_pow_four])) (this j)
      rwa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg] at u
    · obtain ⟨s, s0, s1⟩ := v532100 r sl o.1 st (x := ρ.e (σ, k)) (fun m => n (t1 _ m (σ, k) (by simp))) fun h m =>
        (mem_span_singleton.1 (v049065 ρ.e (W := (span ℂ {ρ.e (σ, k)}).comap ((B D.L).flip (ρ.e (σ, k)))) fun j d => by
          rw [show j = (j.1, 1) from Prod.ext rfl (t1 h m j d)]
          exact mem_span_singleton.2 ⟨_, (ρ.wt _ _).symm⟩)).imp fun _ => Eq.symm
      exact ⟨s, s0, s1.mono (w389279 g _), fun z => (n z).elim⟩
  choose s s0 s1 s2 using t2
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (Fin ρ.r × Fin 3) ℂ (w295602 D.n ℂ), ∀ i, e i = s i • ρ.e i :=
    ⟨ρ.e.unitsSMul fun i => Units.mk0 (s i) (s0 i), fun i => Module.Basis.unitsSMul_apply i⟩
  have e1 : ∀ σ, e (σ, 1) = ρ.e (σ, 1) := fun σ => by rw [he, s2 _ rfl, one_smul]
  simp only [← he] at s1
  exact ⟨⟨ρ.r, e, fun i j => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((s1 i j).imp fun P p => ⟨p.1, p.2.2.2⟩),
    fun σ => e1 σ ▸ ρ.tor σ, fun σ i => by rw [e1, he, mulVec_smul, ρ.wt, smul_comm], ρ.ω, ρ.a,
    ⟨ρ.w481399.1, ρ.w481399.2.1, fun i => by rw [he, mulVec_smul, ρ.w481399.2.2, smul_comm]⟩, ρ.J, by simp only [e1]; exact ρ.w088828⟩, s1⟩

theorem v852754 (g : w961495 F G) (r : w766331 F) (sc : w245322 F) : w057177 G := fun D 𝔱 R sd st o => by
  obtain ⟨ρ, s⟩ := w808087 g.1 r sc ⟨sd.1, sd.2.1⟩ st o
  obtain ⟨ω, a, w, c⟩ := v407895 g.1 (w244288 g.1 sd.1 2) (sd.2.1.1.trans (up g.1 R 0 2)) ρ s
  exact ⟨{ ρ with ω := ω, a := a, w481399 := c }, fun i => (s i).mono (g.v858917 R 2), w.mono (g.v858917 R 5)⟩
end w399838.w424436.w946992
