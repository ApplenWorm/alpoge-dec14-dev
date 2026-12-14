import P.M42459
import P.M80173
import P.M09232
import P.M83603
import P.M73764
import P.M53942
set_option autoImplicit false

noncomputable section
namespace w249175.P.w078161
open Matrix
open w239205.T (v885827 w111766 w292459 w457959 v229546 w433119)
open w242173.K (w421579 V w443008 sym)

theorem w196515 {g : ℕ} {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ} (h : w457959 (RingHom.id ℂ) Λ X) :
    ∃ (n : ℕ) (f : (Fin g → ℂ) → Fin n → ℂ), w457959 (RingHom.id ℂ) Λ f := by
  obtain ⟨h1, h2, h3⟩ := w153892 (Fintype.equivFin ι).symm h.diff
  exact ⟨_, fun z => X z ∘ (Fintype.equivFin ι).symm, h1, fun z e => h.ne z ((h2 (X z) 0).1 e),
    fun z w => (exists_congr fun c => h2 (X z) (c • X w)).trans (h.inj z w),
    fun z t c e => h.w729444 z t c ((h2 _ (c • X z)).1 ((h3 z t).symm.trans e)), h.w115587,
    fun z _ _ _ => ⟨1, X z ∘ (Fintype.equivFin ι).symm, (one_smul ℂ (X z ∘ (Fintype.equivFin ι).symm)).symm⟩⟩

theorem tor (w124499 : w249175.w778952) {g m : ℕ} {T : Type} [AddGroup T] (u : (Fin g → ℂ) →+ T) (k : v885827 u.ker) (mem : T → Fin m → Prop) (val : T → Fin m → Fin m → ℂ)
    (h0 : ∀ P, ∃ j, mem P j) (h1 : ∀ P j, mem P j → val P j j = 1) (h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i)
    (h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k) (h4 : ∀ P Q j, mem P j → mem Q j → (∀ i, val P j i = val Q j i) → P = Q)
    (h5 : ∀ j i, IsOpen {z | mem (u z) j} ∧ DifferentiableOn ℂ (fun z => val (u z) j i) {z | mem (u z) j}) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ) (j : V (Fin g) →+ T) (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ),
      w421579 Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧ (∀ a, j a = u (N *ᵥ w443008 Ω a)) ∧ j.ker ≤ w433119 g ∧ (∀ l ∈ w433119 g, j (n • l) = 0) ∧ (∀ z, z ∈ Λ ↔ u (N *ᵥ z) = 0) ∧ v885827 Λ ∧
      (∃ (n : ℕ) (Λ' : AddSubgroup (Fin g → ℂ)) (f : (Fin g → ℂ) → Fin n → ℂ), Λ ≤ Λ' ∧ w457959 (RingHom.id ℂ) Λ' f) ∧ w292459 Λ H ϑ ∧
      (∀ a b, (v229546 H (w443008 Ω a) (w443008 Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
      ∀ z i, mem (u (N *ᵥ z)) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u (N *ᵥ z)) i := by
  have w130284 : w111766 u.ker fun (W : Set (Fin g → ℂ)) (q : (Fin g → ℂ) → Fin m → ℂ) => ∃ j, W = {z | mem (u z) j} ∧ q = fun z => val (u z) j := by
    refine ⟨fun x => ?_, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := h0 (u x)
      exact ⟨{z | mem (u z) j}, fun z => val (u z) j, hj, j, rfl, rfl⟩
    · rintro _ _ ⟨j, rfl, rfl⟩
      exact ⟨(h5 j j).1, differentiableOn_pi.2 fun i => (h5 j i).2, w565990 (j := j) (h5 j j).1 fun z hz => h1 (u z) j hz⟩
    · rintro _ _ _ _ ⟨j, rfl, rfl⟩ ⟨j', rfl, rfl⟩
      exact ⟨fun z => val (u z) j' j, (h5 j' j).2.mono Set.inter_subset_right, fun z hz => funext fun i => h3 (u z) j j' i hz.1 hz.2⟩
    · rintro l hl _ _ ⟨j, rfl, rfl⟩
      have e : ∀ z, u (z + l) = u z := fun z => by rw [map_add, show u l = 0 from hl, add_zero]
      exact ⟨j, Set.ext fun z => iff_of_eq (congrArg (mem · j) (e z)), funext fun z => congrArg (val · j) (e z)⟩
  obtain ⟨H, ϑ, w589363, w370961⟩ := w130284.v384309 k
  have t1 : ∀ z i, mem (u z) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u z) i := fun z i p => w370961 _ _ ⟨i, rfl, rfl⟩ z p
  have t2 : ∀ z, ϑ z ≠ 0 := fun z e => by
    obtain ⟨j, hj⟩ := h0 (u z)
    obtain ⟨κ, n, p⟩ := t1 z j hj
    have e1 : κ * val (u z) j j = 0 := congrFun (p.symm.trans e) j
    rw [h1 _ j hj, mul_one] at e1
    exact n e1
  have w823203 : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → u z = u w := fun z w κ e => by
    obtain ⟨i, hi⟩ := h0 (u z)
    obtain ⟨j, hj⟩ := h0 (u w)
    obtain ⟨a, ha, p⟩ := t1 z i hi
    obtain ⟨b, -, q⟩ := t1 w j hj
    rw [p, q] at e
    exact v477196 mem val h1 h2 h3 h4 hi hj ha e
  obtain ⟨p1, p2, w042049⟩ := w589363.v585129 k fun e => t2 0 (congrFun e 0)
  obtain ⟨Ω, N, n, sg, dt, n0, f1, f2, w207706⟩ := w124499 g u.ker H k (v592540 u.ker k.1 p1 fun v w573381 =>
    (w823203 v 0 1 (by rw [one_smul, ← w042049 v w573381 0, zero_add])).trans (map_zero u)) p2
  obtain ⟨P, hP⟩ := sg.w867373
  obtain ⟨j, Λ, hj, hΛ⟩ := hom u N P
  rw [hP] at hj
  obtain ⟨Λ', l1, w079641⟩ := w239205.T.w532184 sg
  obtain ⟨n', f, w166225⟩ := w196515 w079641
  have e : ∀ z y, v229546 (Nᴴ * H * N) z y = v229546 H (N *ᵥ z) (N *ᵥ y) := w676138 H N
  refine ⟨Ω, N, n, j, Λ, Nᴴ * H * N, fun z => ϑ (N *ᵥ z), sg, dt, n0, hj, fun a ha => f1 a ((hj a).symm.trans ha), fun l hl => (hj _).trans (f2 l hl), hΛ,
    w502884 dt u.ker Λ hΛ k, ⟨n', Λ', f, fun z hz => ?_, w166225⟩, ⟨isHermitian_conjTranspose_mul_mul N w589363.w735293, w301269 N w589363.diff, fun l hl => ?_⟩,
    fun a b => by rw [e, w207706], fun z => t2 _, fun z w κ q => (hΛ _).2 ?_, fun z i => t1 _ i⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP] at hz ⊢
    exact (l1 a).2 (f1 a ((hΛ _).1 hz))
  · obtain ⟨χ, c1, c2⟩ := w589363.w443008 (N *ᵥ l) ((hΛ l).1 hl)
    refine ⟨χ, c1, fun z => ?_⟩
    rw [e, e]
    exact (congrArg ϑ (mulVec_add N z l)).trans (c2 _)
  · rw [mulVec_sub, map_sub, w823203 _ _ κ q, sub_self]

end w249175.P.w078161
