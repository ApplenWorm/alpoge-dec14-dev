module
public import P.M72557
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870
open w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w667230

namespace w783363
variable {k : Type} [Field k] {V : w667230 k} {F : Type} [Field F] [Algebra k F]

def w202249 (x : V.X) : V.X.presheaf.stalk x ≃+* w461946 x :=
  RingEquiv.ofBijective (algebraMap (V.X.presheaf.stalk x) V.K).rangeRestrict
    ⟨fun _ _ h => w860346 x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

def tov294081 (P : V.v294081 F) : w439130.V.v294081 V.K F where
  A := w461946 P.pt
  φ := P.eval.comp (w202249 P.pt).symm.toRingHom

theorem w381544 (P : V.v294081 F) (f : V.K) : f ∈ (tov294081 P).A ↔ w078076 P.pt f := Iff.rfl

private theorem w565665 (P : V.v294081 F) (y : w461946 P.pt) : (tov294081 P).φ y = P.v080867 y := by
  obtain ⟨_, a, rfl⟩ := y
  rw [w667230.v294081.w118507]
  exact congrArg P.eval ((RingEquiv.symm_apply_eq _).2 rfl)

theorem w099334 (P : V.v294081 F) : (tov294081 P).val = P.v080867 := by
  funext y
  unfold w439130.V.v294081.val
  split_ifs with h
  · exact w565665 P ⟨y, h⟩
  · show 0 = Function.extend (algebraMap _ V.K) P.eval 0 y
    rw [Function.extend_apply' _ _ _ h]
    rfl

private theorem w331018 (P : V.v294081 F) {σ : Type} {w : σ → V.K} (hw : ∀ j, w078076 P.pt (w j))
    (p : MvPolynomial σ ℤ) : w078076 P.pt (MvPolynomial.aeval w p) ∧
      P.v080867 (MvPolynomial.aeval w p) = MvPolynomial.aeval (P.v080867 ∘ w) p := by
  let w₀ : σ → w461946 P.pt := fun j => ⟨w j, hw j⟩
  have key : ∀ {S : Type} [CommRing S] (ψ : w461946 P.pt →+* S),
      ψ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (ψ ∘ w₀) p := by
    intro S _ ψ
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
      RingHom.ext_int (ψ.comp _) (algebraMap ℤ S)]
  have h₁ : MvPolynomial.aeval w p = ((MvPolynomial.aeval w₀ p : w461946 P.pt) : V.K) :=
    (key (w461946 P.pt).subtype).symm
  have h₂ : (tov294081 P).φ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (P.v080867 ∘ w) p :=
    (key (tov294081 P).φ).trans (congrArg (fun u => MvPolynomial.aeval u p) (funext fun j => w565665 P (w₀ j)))
  rw [h₁]
  exact ⟨(MvPolynomial.aeval w₀ p).2, (w565665 P _).symm.trans h₂⟩

theorem w584634 [NumberField k] {G G' : ℕ → ℕ} (hG : Lift G G') (hL : v074912.v602443 G) {q s g : ℕ}
    (𝒜 : V.v420879 q s) (h𝒜 : 𝒜.v074912 g) [NumberField F] (P : V.v294081 F) (hP : P.pt ∈ (𝒜.U 0).1) {f : V.K}
    (hf : w854558 g 𝒜.τ f) (hreg : ¬ w078076 P.pt f) : w536890 (G' g) (P.v080867 ∘ 𝒜.τ) := by
  obtain ⟨-, -, -, -, w362630, -, -, -, w912555, -⟩ := hL
  have hlt : ∀ b, b < G b := fun b => calc
    b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.1.2 b
  have hmono : ∀ {σ : Type} {e e' : ℕ} (H : MvPolynomial σ ℤ), e ≤ e' → v992012 e H → v992012 e' H :=
    fun _ he hH => ⟨hH.1.trans he, hH.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  let E : w198150 := ⟨V.K, Fin V.dim, 𝒜.τ, 𝒜.independent⟩
  have hsg := h𝒜.1
  have hbase : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hdim : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hbase
  have w977455 : E.w889322 g (𝒜.t 0) := ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
    h𝒜.2 0⟩
  have hgen : f ∈ gen (𝒜.t 0) := by rw [𝒜.w891976]; trivial
  obtain ⟨a, b, -, hb, w055743, hab⟩ := w362630 E g (Fin s) (𝒜.t 0) f w977455 hf hgen
  have ht : ∀ j, w078076 P.pt (𝒜.t 0 j) := fun j =>
    (𝒜.w817967 0 (𝒜.t 0 j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hspec : w440010 (𝒜.t 0) (P.v080867 ∘ 𝒜.t 0) := fun p hp => by
    rw [← (w331018 P ht p).2, hp, ← map_zero (algebraMap k V.K), w667230.v294081.v728586, map_zero]
  have w107972 : MvPolynomial.aeval (P.v080867 ∘ 𝒜.t 0) b = 0 := by
    rw [← (w331018 P ht b).2]
    by_contra w713276
    have hunit := (w667230.v294081.w603097 P).1 w713276
    rw [(eq_inv_mul_iff_mul_eq₀ w055743).2 hab] at hreg
    exact hreg ((w461946 P.pt).mul_mem hunit.2.2 (w331018 P ht a).1)
  obtain ⟨H, w152520, w954584, hH⟩ := w912555 E (G g) (Fin s) (𝒜.t 0) 𝒜.base b rfl
    (fun l => let ⟨R, w221876, hRb, hR⟩ := h𝒜.2 0 l; ⟨R, w221876, hmono R (hlt g).le hRb, hR⟩) hb w055743
  have w453135 : Monotone fun n => G^[n] g :=
    monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact (hlt _).le
  have w633919 : G (G g) ≤ G' g := (w453135 (by norm_num : 2 ≤ 99)).trans (hG.2 g)
  have hz : MvPolynomial.aeval ((P.v080867 ∘ 𝒜.t 0) ∘ 𝒜.base) H = 0 := hH F _ hspec w107972
  exact ⟨H, w152520, hmono H w633919 w954584, hz⟩

end w783363

open w783363 in
theorem w143283 : w783363 := by
  intro G G' hG hL k _ _ V q s 𝒜 F _ _ _ P hP
  refine ⟨tov294081 P, w099334 P, fun g h𝒜 => ?_⟩
  by_cases hgen : w845992 g 𝒜.τ (tov294081 P)
  · exact Or.inr hgen
  · simp only [w845992, not_forall] at hgen
    obtain ⟨f, hf, hfA⟩ := hgen
    exact Or.inl (w584634 hG hL 𝒜 h𝒜 P hP hf hfA)

end w439130.v875870
