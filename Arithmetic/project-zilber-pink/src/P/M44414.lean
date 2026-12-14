module

public import P.M69870
public import P.M01645
public import P.M48105
public import P.M92491
public import P.M72875
public import P.M09290
public import P.M68071
public import P.M19347

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w572385
open w357961 w357961.w080701 w903466 w904492

def w005858 {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]

theorem w370638 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → w131897 → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : (fun ω α => w026286 E i j s α ω) = fun ω => w005858 i j hij s fun α => E α ω := by
  funext ω α
  by_cases hα : α = i
  · subst hα; simp [w026286, w005858, Function.update]
  · simp [w026286, w005858, Function.update, hα]

theorem w440379 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → w131897 → ZMod m}
    (hE : w369767 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (s : ZMod m) :
    w369767 fun ω α => w026286 E i j s α ω := by
  rw [w370638 E hij s]
  exact w063112.w523873 hE (w005858 i j hij s)

theorem w285948 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → w131897 → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : w704569 (fun ω α => w026286 E i j s α ω) (fun ω α => E α ω) := by
  rw [w370638 E hij s]
  exact w063112.w733382 (fun ω α => E α ω) (w005858 i j hij s)

theorem w148087 {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ}
    (h : w704569 Z Z') (h' : w704569 Z' Z) : w851296 W Z = w851296 W Z' := w715882 h h'

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)

open Classical in
theorem w524982 (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (w573381 : v ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : w131897 → Γ₁} {R : w131897 → Γ} {Z₀ : w131897 → Θ}
    (hT : Loc T) (w286941 : w369767 R) (hi : Indep Z₀ R) (hfix : ∀ w ∈ N, v050344 Z₀ (z w)) (w658307 : w704569 T Z₀) (t : ℝ≥0)
    (r : OnePoint (ZMod p)) :
    w225675 (v812354 p (insert v N) (Function.update z v (t • w851296 W (v908891 T R))) r) ^ 2 =
      w225675 (v812354 p (insert v N) (Function.update z v (t • w851296 W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R := by
  have hTR : Indep T R := hi.mono w658307 (w063112.w656511 R)
  have hF : t • w851296 W (v908891 T R) = t • w851296 W T ⊞₂ t • w851296 W R := by
    rw [(w878789 hTR).1, w539883.w658576]
  rw [hF]
  let ρ := v343061 (K := w702044 p) p
  have hlift : ∀ u : W.M.F, (fun w => Function.update (Function.extend ρ z 0) (ρ v) u (ρ w)) =
      Function.update z v u := by
    intro u; funext w
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw, Function.update_of_ne (fun h => hw (ρ.injective h)),
        ρ.injective.extend_apply]
  have hconv : ∀ u : W.M.F, v812354 p (insert v N) (Function.update z v u) r =
      w926984 p (insert (ρ v) (Finset.map ρ N)) (Function.update (Function.extend ρ z 0) (ρ v) u) (ρ r) := by
    intro u
    rw [← Finset.map_insert, w560388.v819237.w106677, hlift u]
  rw [hconv, hconv]
  have hw : ρ v ∉ Finset.map ρ N := by
    rw [Finset.mem_map' ρ]; exact w573381
  have w774790 : ∀ w ∈ Finset.map ρ N, v050344 Z₀ (Function.extend ρ z 0 w) := by
    intro w hw'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw'
    rw [ρ.injective.extend_apply]
    exact hfix a ha
  exact w938860 p (Finset.map ρ N) (Function.extend ρ z 0) hw hT w286941 hi w774790 w658307 t (ρ r)

section w199009
variable {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)

theorem w355826 (hb : ∀ α, w849085 n (b α)) {E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) (s : ℤ) :
    v050344 (fun ω α => E α ω) (w839212 S n b E none (some (.inr j)) s) := by
  have w713276 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  exact (Cone.w320221 S hb (w440379 hE w713276 _)).mono (w285948 E w713276 _)

theorem w315487 (hb : ∀ α, w849085 n (b α)) {E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) {Θ : Type} {Z₀ : w131897 → Θ} (w478534 : w704569 (fun ω α => E α ω) Z₀)
    (w : OnePoint (ZMod p)) : v050344 Z₀ (w072395 (w839212 S n b E none (some (.inr j))) w) := by
  induction w using OnePoint.rec with
  | infty => simp only [w072395]; rw [OnePoint.elim_infty]; exact v887503.w918122 Z₀
  | coe a =>
    simp only [w072395]
    exact (w355826 S j b hb hE _).mono w478534

open Classical in
theorem w217803 (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (w573381 : v ∉ N)
    (hb : ∀ α, w849085 n (b α)) {E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    {Γ₁ Γ Θ : Type} [Fintype Γ] {T : w131897 → Γ₁} {R : w131897 → Γ} {Z₀ : w131897 → Θ} (hT : Loc T) (w286941 : w369767 R)
    (hi : Indep Z₀ R) (w478534 : w704569 (fun ω α => E α ω) Z₀) (w658307 : w704569 T Z₀) (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    w225675 (v812354 p (insert v N) (Function.update (w072395 (w839212 S n b E none (some (.inr j)))) v
            (t • w851296 W (v908891 T R))) r) ^ 2 =
      w225675 (v812354 p (insert v N) (Function.update (w072395 (w839212 S n b E none (some (.inr j)))) v
        (t • w851296 W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R :=
  w524982 N w573381 _ hT w286941 hi (fun w _ => w315487 S j b hb hE w478534 w) w658307 t r

end w199009

end w883580.w572385
