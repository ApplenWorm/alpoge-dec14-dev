import P.M79422
noncomputable section
namespace w439130.w618655
namespace w124223
open MvPolynomial w902588
open scoped Classical

theorem w524381 {K : Type} [Field K] (a : K) (n : ℤ) : a ^ n = a ^ n.toNat * (a ^ (-n).toNat)⁻¹ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp
  · simp [zpow_neg]

section
variable (hD : w081967) (hT : w285275) (hK : w505023)
variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303}

theorem w607370 (w883164 : w711927) (hC : w628217 Γ C) : ∃ g : Γ.P → ℕ, w733139 g ∧ ∀ π x, w236986 ℂ (C π x).K ≤ g π := by
  obtain ⟨n, w482155, hn⟩ := hC.1
  refine ⟨fun π => n π ^ 2, w482155.pow (w733139.const 2), fun π x => ?_⟩
  obtain ⟨G, hG, hd, hz⟩ := hn π x
  exact (w883164 ℂ (C π x).K (C π x).z G (n π) (C π x).top hG hd hz).2.1

include hT hK

theorem w561194 (hC : w628217 Γ C) : w490344 Γ C fun _ _ => 0 :=
  w490344.congr (hK.const hC hT.zero) fun _ _ => (map_zero _).symm

theorem w455338 (hC : w628217 Γ C) : w490344 Γ C fun _ _ => 1 :=
  w490344.congr (hK.const hC hT.one) fun _ _ => (map_one _).symm

theorem w621754 (hC : w628217 Γ C) {n : Γ.P → ℕ} (w482155 : w733139 n) : w490344 Γ C fun π _ => (n π : (C π _).K) :=
  w490344.congr (hK.const hC (hT.nat w482155)) fun _ _ => (map_natCast _ _).symm

theorem w268064 (hC : w628217 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : w490344 Γ C φ) (hψ : w490344 Γ C ψ) :
    w490344 Γ C fun π x => φ π x - ψ π x :=
  w490344.congr (hK.add hC hφ (hK.mul hC (hK.const hC (hT.neg hT.one)) hψ)) fun _ _ => by simp [sub_eq_add_neg]

theorem w184564 (hC : w628217 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : w490344 Γ C φ) (hψ : w490344 Γ C ψ) :
    w490344 Γ C fun π x => φ π x / ψ π x :=
  w490344.congr (hK.mul hC hφ (hK.inv hC hψ)) fun _ _ => div_eq_mul_inv _ _

theorem w966446 (hC : w628217 Γ C) {a : ∀ π, Γ.X π → ℂ} {φ : ∀ π x, (C π x).K} (ha : w537421 Γ a) (hφ : w490344 Γ C φ) :
    w490344 Γ C fun π x => a π x • φ π x :=
  w490344.congr (hK.mul hC (hK.const hC ha) hφ) fun _ _ => Algebra.smul_def _ _

omit hT in
theorem w388357 {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : w628217 Γ C) (w654577 : w733139 e)
    (hb : ∀ π x f, R π x f → ∃ f', w668302 ℂ f' ≤ e π ∧ R π x f') (hR : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) f,
      w490344 Γ' (ρ.v539520 C) f → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : v282432 Γ fun π x => ∃ f, R π x f :=
  v282432.congr (hK.ex (W := fun _ => Unit) (R := fun π x f => R π x (f ())) e hC w654577
    (fun π x f h => let ⟨f', h1, h2⟩ := hb π x _ h; ⟨fun _ => f', fun _ => h1, h2⟩)
    fun Γ' ρ f hf => hR Γ' ρ (fun π x => f π x ()) (w765830.v601682 hf (Hom.v419109 Γ') fun _ => ()))
    fun _ _ => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

omit hT in
include hD in
theorem w302628 {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : w628217 Γ C) (w654577 : w733139 e)
    (hb : ∀ π x, (∀ f, w668302 ℂ f ≤ e π → R π x f) → ∀ f, R π x f) (hR : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) f,
      w490344 Γ' (ρ.v539520 C) f → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : v282432 Γ fun π x => ∀ f, R π x f :=
  v282432.congr (hD.not (w388357 hK (R := fun π x f => ¬R π x f) e hC w654577
    (fun π x f h => by_contra fun hn => h (hb π x (fun f' hf' => by_contra fun h' => hn ⟨f', hf', h'⟩) f))
    fun Γ' ρ f hf => hD.not (hR Γ' ρ f hf))) fun _ _ => not_exists_not.symm

end
end w124223
end w439130.w618655

