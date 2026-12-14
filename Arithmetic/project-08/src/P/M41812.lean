module
public import P.M60196

@[expose] public section

noncomputable section
namespace w387988.w897473.w785108
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 w387988.w897473 Finset

set_option maxHeartbeats 2000000 in
open Classical in
theorem w768633 (hbl : w648276) (w501619 : w450958) (w247319 : w398081) {G G' : ℕ → ℕ}
    (w513829 : v383889 1 G G') (hrep : w592678 G) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {g k : ℕ} {H₀ H : ℝ} {M : Type} [Fintype M] [DecidableEq M]
    (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394) (w240261 : v686540 𝓑 P₀ y g H₀)
    (w803135 : H₀ ≤ H) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) (hg2 : 2 ≤ g)
    (w004413 : 0 ≤ H₀) (hH : 0 ≤ H) (w839725 : g ≤ G^[99] g)
    {n₁ : ℕ} {Φ₁ : Fin n₁ → K} {w044363 : Finset P.L} {B₁ : Set (v566686 F K)} (hn₁ : n₁ + w044363.card ≤ G^[99] g)
    (hΦ₁ : ∀ f, v208099 F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) (Φ₁ f))
    (w925172 : ∀ u ∈ w044363, u ≠ 0 ∧ w913216 (G^[99] g) (fun p : M × Fin n₁ => P.x (.inr p.1) (Φ₁ p.2)) u)
    (hB₁ : B₁.encard ≤ G^[99] g)
    {n₂ : ℕ} {Φ₂ : Fin n₂ → K} {Λ : Finset K} {w029693 : Finset P.L} {Sc : Finset F} {N : ℕ}
    {B₂ : Set (v566686 F K)} (hn₂ : n₂ + w029693.card ≤ G^[99] (g + k))
    (hΦ₂ : ∀ f, v208099 F 𝓑.t y (G^[99] (g + k)) (G^[99] (g + k) * (1 + H)) (Φ₂ f)) (w646187 : Λ.card ≤ G^[99] g)
    (w706464 : ∀ u ∈ w029693, u ≠ 0 ∧ w913216 (G^[99] (g + k)) (fun p : M × Fin n₂ => P.x (.inr p.1) (Φ₂ p.2)) u)
    (w443799 : Sc.card ≤ G^[99] g) (w399010 : ∀ s ∈ Sc, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H)) (w595136 : 0 < N)
    (hN : N ≤ 2 ^ G^[99] (g + k)) (hB₂ : B₂.encard ≤ G^[99] g)
    {w457383 : Finset K} {S₀ : Finset F} {B₃ : Set (v566686 F K)} (w922565 : w457383.card + S₀.card ≤ G^[99] g)
    (w929725 : ∀ u ∈ w457383, 𝓑.D u ≠ 0 ∧ v208099 F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) u)
    (w209012 : ∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H₀)) (w028606 : B₃.encard ≤ G^[99] g)
    {w357815 : Finset K} {w734571 : Finset F} (w064255 : w357815.card + w734571.card ≤ G g)
    (w002300 : ∀ u ∈ w357815, 𝓑.D u ≠ 0 ∧ v208099 F 𝓑.t y (G g) (G g * (1 + H₀)) u)
    (w970961 : ∀ c ∈ w734571, c ≠ 0 ∧ ht c ≤ G g * (1 + H₀))
    {w257663 : K → Set (v566686 F K)} (w527030 : ∀ f ∈ Λ, (w257663 f).encard ≤ G (G^[99] g))
    {Ξ w264715 : M → Finset P.L} (hT : w971137 (P.pd ∘ Sum.inr) Ξ) (hT' : w971137 (P.pd ∘ Sum.inr) w264715)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ w264715 i)
    (w306442 Ψ : Finset K) (w795795 : w306442 = (w457383 ∪ insert 𝓑.t w357815) ∪ (w457383 ∪ insert 𝓑.t w357815).image 𝓑.D)
    (hΨ : Ψ = (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ w306442)
    (Φ : Fin (n₁ + n₂ + Ψ.card) → K) (w133111 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f)
    (w533180 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f)
    (w700945 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f)
    (w220764 : ∀ f, Φ (Fin.natAdd (n₁ + n₂) f) = (Ψ.equivFin.symm f : K))
    (U 𝒰 : Finset P.L) (S : Finset F) (B : Set (v566686 F K))
    (hU : U = ((Finset.univ ×ˢ w306442).image fun p : M × K => P.x (.inr p.1) p.2) ∪
      ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
        P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, (Matrix.of fun b c => v821038 P (.inr (j c)) b).det} ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => v455516 P j o a₀ a₁ i) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
        P.pd (.inr i) (v455516 P j o a₀ a₁ i)) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => v739766 P j o a₀ a₁ i) ∪
      ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.v185394 × M =>
        w495069 P j p.1 p.2))
    (h𝒰 : 𝒰 = w044363 ∪ w029693 ∪ U) (hS : S = Sc ∪ w734571 ∪ S₀ ∪ {(N : F)})
    (hB : B = B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, w257663 f) :
    n₁ + n₂ + Ψ.card + 𝒰.card + S.card ≤ G' (g + k) ∧
      (∀ f, v208099 F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ w913216 (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' (g + k) * (1 + H)) ∧ B.encard ≤ G' g := by
  set w962642 : Finset K := insert 𝓑.t w357815 with w144456
  set dt : P.L := (Matrix.of fun b c => v821038 P (.inr (j c)) b).det with hdt
  have w213236 : ∀ u ∈ w962642, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.w308399]; exact one_ne_zero
    · exact (w002300 u hu).1
  obtain ⟨hTi, w818189, w229610, w532039, w243289, h2g, w957931, w151259⟩ := w916908 hbl w513829 g k
  obtain ⟨hlt, -, -, -, w252694, -⟩ := hbl G w513829.1
  have w004203 : G g ≤ G^[110] g := w818189 1 (by norm_num) g le_rfl
  have w066480 : G (G g) ≤ G^[110] g := w818189 2 (by norm_num) g le_rfl
  have w523939 : G^[99] g ≤ G^[110] g := w818189 99 (by norm_num) g le_rfl
  have w999030 : G (G^[99] g) ≤ G^[110] g := by
    have := w818189 100 (by norm_num) g le_rfl
    rwa [Function.iterate_succ_apply'] at this
  have w002604 : G^[99] (g + k) ≤ G^[110] (g + k) := hTi 99 (by norm_num) (g + k) le_rfl
  have w740881 : g + 1 ≤ G^[110] g := by omega
  have w857782 : 1 ≤ G^[110] (g + k) := by omega
  have w995822 : 1 ≤ G^[110] g := by omega
  have w690640 : N ≤ G^[110] (g + k) := by
    have h2 : 2 ^ G^[99] (g + k) ≤ G^[99 + 1] (g + k) := (w252694 99 (g + k) _ _ le_rfl le_rfl).2.2.2.1
    exact hN.trans (h2.trans (hTi 100 (by norm_num) (g + k) le_rfl))
  have w859584 : Fintype.card 𝓑.v185394 ≤ g := w240261.card_le
  have hMg : Fintype.card M ≤ g := hM
  have w645150 : g < 2 ^ g := by
    exact Nat.lt_two_pow_self
  have w428154 : Fintype.card 𝓑.v185394 + 10 ≤ G^[110] (g + k) := by
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega
  have w944431 : G^[110] (g + k) ^ 2 ≤ G^[110] (g + k) ^ 10 := Nat.pow_le_pow_right w857782 (by norm_num)
  have w561615 : G^[110] (g + k) ≤ G^[110] (g + k) ^ 2 := Nat.le_self_pow (by norm_num) _
  have w652227 : G^[110] g ^ 2 ≤ G^[110] g ^ 10 := Nat.pow_le_pow_right w995822 (by norm_num)
  have w804518 : 2 * G^[110] (g + k) ^ 2 ≤ G' (g + k) := by linarith
  have w002358 : G^[110] (g + k) ≤ G' (g + k) := by linarith
  have w017663 : w241222 (Fintype.card 𝓑.v185394) ≤ G' (g + k) := by
    have := Nat.pow_le_pow_left w428154 10
    unfold w241222
    linarith
  have w351038 : (1 : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast w857782
  have w545546 : ((G g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast w004203.trans w229610
  have w139155 : ((G (G g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast w066480.trans w229610
  have w520892 : ((G^[99] g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast w523939.trans w229610
  have w664147 : ((G (G^[99] g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast w999030.trans w229610
  have w764344 : ((G^[99] (g + k) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast w002604
  have w617250 : g ≤ G g := (hlt g).le
  have w417284 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have w464022 : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have w536921 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  have w723113 : H₀ ≤ G^[99] g * (1 + H₀) := by nlinarith
  have w694793 := w408944 hrep hlt w240261 hg2
  have w147308 : ∀ f ∈ Ψ, v208099 F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f := by
    intro f hf
    have up : ∀ {a : ℕ} {b : ℝ}, v208099 F 𝓑.t y a b f → a ≤ G^[110] (g + k) →
        b ≤ G^[110] (g + k) * (1 + G^[110] (g + k) * (1 + H)) →
          v208099 F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f :=
      fun h ha hb => w105814 h ha hb w804518 hH
    simp only [hΨ, w795795, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ((hu | hu) | ⟨u, hu, rfl⟩)
    · exact up (w694793.2 a).1 (w004203.trans w229610)
        (w741004 (by positivity) w545546 w351038 w004413 w803135)
    · exact up (w694793.2 a).2 (w066480.trans w229610)
        (w650298 (by positivity) w139155 (by positivity) w545546 w004413 w803135)
    · exact up (w929725 f hu).2 (w523939.trans w229610)
        (w741004 (by positivity) w520892 w351038 w004413 w803135)
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact up w694793.1 (by omega)
          (le_trans (by linarith) (w741004 zero_le_one w351038 w351038 w004413 w803135))
      · exact up (w002300 f hu).2 (w004203.trans w229610)
          (w741004 (by positivity) w545546 w351038 w004413 w803135)
    · rcases hu with hu | hu
      · exact up (w465574 hrep w240261 w839725 w723113 (w929725 u hu).2).1 (w999030.trans w229610)
          (w650298 (by positivity) w664147 (by positivity) w520892 w004413 w803135)
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact up (w465574 hrep w240261 le_rfl le_rfl w694793.1).1 (w004203.trans w229610)
            (w741004 (by positivity) w545546 w351038 w004413 w803135)
        · exact up (w465574 hrep w240261 w617250 w536921 (w002300 u hu).2).1 (w066480.trans w229610)
            (w650298 (by positivity) w139155 (by positivity) w545546 w004413 w803135)
  have w693839 : ∀ b, 𝓑.s b ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have w498498 : ∀ b, 𝓑.D (𝓑.s b) ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a => 𝓑.D (𝓑.s a)) (Finset.mem_univ b)))
  have w533352 : ∀ f ∈ w306442, f ∈ Ψ := fun f hf => by
    rw [hΨ]
    exact Finset.mem_union_right _ hf
  have w010737 : 𝓑.t ∈ Ψ := w533352 _ (by
    rw [w795795]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have w710348 : ∀ f ∈ w306442, f ≠ 0 := by
    intro f hf
    rw [w795795] at hf
    rcases Finset.mem_union.1 hf with hf | hf
    · intro h0
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (w929725 f hf).1 (by rw [h0, map_zero])
      · exact w213236 f hf (by rw [h0, map_zero])
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      rcases Finset.mem_union.1 hu with hu | hu
      · exact (w929725 u hu).1
      · exact w213236 u hu
  have hq : ∀ {u : P.L}, w913216 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u →
      w913216 (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u :=
    fun h => w326829 w501619 (by omega) _ h
  have w974228 : ∀ i f (hf : f ∈ Ψ),
      w913216 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) (P.x (.inr i) f) := by
    intro i f hf
    have h := (w915497 w501619 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩))).1
    simp only [w700945] at h
    exact h
  have hqt : ∀ i l, w913216 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) := by
    intro i l
    have h := (w915497 w501619 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, w010737⟩)) (l, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, w010737⟩))).2.1
    simp only [w700945] at h
    exact h
  have w484620 := w247319 F K w240261.w482450 𝓑 M P j
  have w445037 : dt ≠ 0 := by
    intro h0
    have hinv : (Matrix.of fun b c => v821038 P (.inr (j c)) b)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _
        (by rw [show (Matrix.of fun b c => v821038 P (.inr (j c)) b).det = 0 from h0]; exact not_isUnit_zero)
    apply w484620.1 a₀ o ho
    simp only [w495069, w006719, hinv, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  have w624771 := w347398 w501619 P j o a₀ a₁ Φ
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, w693839 b⟩))
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, w498498 b⟩)) (fun b => w700945 _ _) (fun b => w700945 _ _) ho w445037
    w484620.1
  have hnr : ∀ i, i ∉ insert o (Set.range j) → i ∉ Set.range j := fun i hi h => hi (Set.mem_insert_of_mem _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have w348505 : w962642.card ≤ w357815.card + 1 := Finset.card_insert_le _ _
    have w126885 : w306442.card ≤ 2 * (w457383.card + w962642.card) := by
      rw [w795795]
      have h1 := Finset.card_union_le w457383 w962642
      have h2 : ((w457383 ∪ w962642).image 𝓑.D).card ≤ (w457383 ∪ w962642).card := Finset.card_image_le
      have h3 := Finset.card_union_le (w457383 ∪ w962642) ((w457383 ∪ w962642).image 𝓑.D)
      omega
    have w346719 : Ψ.card ≤ 2 * Fintype.card 𝓑.v185394 + w306442.card := by
      rw [hΨ]
      have h1 : (Finset.univ.image 𝓑.s).card ≤ Fintype.card 𝓑.v185394 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h2 : (Finset.univ.image fun a => 𝓑.D (𝓑.s a)).card ≤ Fintype.card 𝓑.v185394 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h3 := Finset.card_union_le (Finset.univ.image 𝓑.s) (Finset.univ.image fun a => 𝓑.D (𝓑.s a))
      have h4 := Finset.card_union_le (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) w306442
      omega
    have hUc : U.card ≤ Fintype.card M * w306442.card + Fintype.card M * Fintype.card M + 2 +
        Fintype.card M + Fintype.card M + Fintype.card M + Fintype.card 𝓑.v185394 * Fintype.card M := by
      have c1 : ((Finset.univ ×ˢ w306442).image fun p : M × K => P.x (.inr p.1) p.2).card ≤
          Fintype.card M * w306442.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_univ])
      have c2 : ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
          P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t).card ≤ Fintype.card M * Fintype.card M :=
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, Fintype.card_prod]))
      have w915672 : ({1, dt} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have w905775 : ∀ φ : M → P.L,
          ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image φ).card ≤ Fintype.card M :=
        fun φ => Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))
      have w548892 : ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image
          fun p : 𝓑.v185394 × M => w495069 P j p.1 p.2).card ≤ Fintype.card 𝓑.v185394 * Fintype.card M :=
        Finset.card_image_le.trans (by
          rw [Finset.card_product, Finset.card_univ]
          exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])))
      rw [hU]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ w548892)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (w905775 _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (w905775 _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (w905775 _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ w915672)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)
    have w067433 : 𝒰.card ≤ w044363.card + w029693.card + U.card := by
      rw [h𝒰]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hSc : S.card ≤ Sc.card + w734571.card + S₀.card + 1 := by
      rw [hS]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_singleton _).le)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have w022956 : Fintype.card M * w306442.card ≤ G^[110] (g + k) * (6 * G^[110] (g + k)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have w432643 : Fintype.card M * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hIM : Fintype.card 𝓑.v185394 * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : G^[110] (g + k) * G^[110] (g + k) = G^[110] (g + k) ^ 2 := (sq _).symm
    nlinarith
  ·
    intro f
    induction f using Fin.addCases with
    | left f₁₂ =>
      induction f₁₂ using Fin.addCases with
      | left f₁ =>
        rw [w133111]
        exact w105814 (hΦ₁ f₁) (w523939.trans w229610) (w741004 (by positivity) w520892 w351038 w004413 w803135) w804518 hH
      | right f₂ =>
        rw [w533180]
        exact w105814 (hΦ₂ f₂) w002604 (w741004 (by positivity) w764344 w351038 hH le_rfl) w804518 hH
    | right f₃ =>
      have e : Φ (Fin.natAdd (n₁ + n₂) f₃) = (Ψ.equivFin.symm f₃ : K) := w220764 f₃
      rw [e]
      exact w147308 _ (Ψ.equivFin.symm f₃).2
  ·
    intro u hu
    rw [h𝒰] at hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · refine ⟨(w925172 u hu).1, w326829 w501619 (show G^[99] g ≤ G' (g + k) by omega) _
          (w424041 w501619 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.castAdd n₂ p.2)))
            (fun p => by simp only [w133111]) (w925172 u hu).2)⟩
      · refine ⟨(w706464 u hu).1, w326829 w501619 (show G^[99] (g + k) ≤ G' (g + k) by omega) _
          (w424041 w501619 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.natAdd n₁ p.2)))
            (fun p => by simp only [w533180]) (w706464 u hu).2)⟩
    · rw [hU] at hu
      have hqf := fun {v : P.L} (h : w913216 (w241222 (Fintype.card 𝓑.v185394))
          (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) v) =>
        w326829 w501619 w017663 _ h
      rcases Finset.mem_union.1 hu with hu | h7
      · rcases Finset.mem_union.1 hu with hu | w911673
        · rcases Finset.mem_union.1 hu with hu | h5
          · rcases Finset.mem_union.1 hu with hu | h4
            · rcases Finset.mem_union.1 hu with hu | h3
              · rcases Finset.mem_union.1 hu with h1 | h2
                · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 h1
                  have hf := (Finset.mem_product.1 hp).2
                  exact ⟨(map_ne_zero (P.x (.inr i))).2 (w710348 f hf), hq (w974228 i f (w533352 f hf))⟩
                · obtain ⟨⟨i, l⟩, hp, rfl⟩ := Finset.mem_image.1 h2
                  have w425870 : i ≠ l := (Finset.mem_filter.1 hp).2
                  refine ⟨fun h0 => ?_, hq (hqt i l)⟩
                  have hmem := hdiff i l (Ne.symm w425870)
                  rcases Finset.mem_union.1 hmem with hm | hm
                  · exact (hT.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
                  · exact (hT'.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
              · rcases Finset.mem_insert.1 h3 with rfl | h3
                · exact ⟨one_ne_zero, hq (w915497 w501619 _ (o, Fin.natAdd (n₁ + n₂)
                    (Ψ.equivFin ⟨_, w010737⟩)) (o, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, w010737⟩))).2.2⟩
                · rw [Finset.mem_singleton.1 h3]
                  exact ⟨w445037, hqf w624771.1⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h4
              have hi' := (Finset.mem_filter.1 hi).2
              refine ⟨?_, hqf (w624771.2.2 i hi').1⟩
              simp only [v455516]
              exact div_ne_zero (div_ne_zero (w484620.1 _ _ (hnr i hi')) (w484620.1 _ _ ho))
                (div_ne_zero (w484620.1 _ _ (hnr i hi')) (w484620.1 _ _ ho))
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h5
            have hi' := (Finset.mem_filter.1 hi).2
            refine ⟨fun h0 => ?_, hqf (w624771.2.2 i hi').2.1⟩
            apply (w484620.2 o ho a₀ a₁ ha i hi').1
            simp only [v739766, h0, zero_div]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 w911673
          have hi' := (Finset.mem_filter.1 hi).2
          exact ⟨(w484620.2 o ho a₀ a₁ ha i hi').1, hqf (w624771.2.2 i hi').2.2⟩
      · obtain ⟨⟨a, i⟩, hp, rfl⟩ := Finset.mem_image.1 h7
        have hi' := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
        exact ⟨w484620.1 a i hi', hqf (w624771.2.1 a i hi')⟩
  ·
    intro c hc
    rw [hS] at hc
    have w682316 : ((G^[110] (g + k) : ℕ) : ℝ) ≤ G' (g + k) := by exact_mod_cast w002358
    have w385406 : (1 : ℝ) ≤ 1 + H := by linarith
    rcases Finset.mem_union.1 hc with hc | hc
    · rcases Finset.mem_union.1 hc with hc | hc
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact ⟨(w399010 c hc).1, (w399010 c hc).2.trans
            (mul_le_mul_of_nonneg_right (w520892.trans w682316) (by linarith))⟩
        · exact ⟨(w970961 c hc).1, (w970961 c hc).2.trans
            (mul_le_mul (w545546.trans w682316) (by linarith) (by linarith) (by positivity))⟩
      · exact ⟨(w209012 c hc).1, (w209012 c hc).2.trans
          (mul_le_mul (w520892.trans w682316) (by linarith) (by linarith) (by positivity))⟩
    · rw [Finset.mem_singleton.1 hc]
      refine ⟨Nat.cast_ne_zero.2 (by omega), (w455583 N).trans ?_⟩
      have w271105 : (N : ℝ) ≤ G' (g + k) := by exact_mod_cast w690640.trans w002358
      have : (0 : ℝ) ≤ G' (g + k) := by positivity
      nlinarith
  ·
    have w083233 : G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) ≤ G' g := by
      have hm : Λ.card * G (G^[99] g) ≤ G^[110] g * G^[110] g :=
        Nat.mul_le_mul (by omega) w999030
      have hsq : G^[110] g * G^[110] g = G^[110] g ^ 2 := (sq _).symm
      have w137482 : G^[110] g ≤ G^[110] g ^ 2 := Nat.le_self_pow (by norm_num) _
      nlinarith
    have hBe : B.encard ≤ ((G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) : ℕ) : ℕ∞) := by
      rw [hB]
      push_cast
      refine (Set.encard_union_le _ _).trans (add_le_add ((Set.encard_union_le _ _).trans
        (add_le_add ((Set.encard_union_le _ _).trans (add_le_add hB₁ hB₂)) w028606)) ?_)
      refine (Finset.set_encard_biUnion_le Λ w257663).trans ?_
      refine (Finset.sum_le_sum fun f hf => w527030 f hf).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    exact hBe.trans (by exact_mod_cast w083233)

end w387988.w897473.w785108
