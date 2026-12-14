import P.M30598
import P.M43741
import P.M35146

set_option autoImplicit false
noncomputable section
namespace w957154.V
open MvPolynomial Filter Topology Classical w848704 w957154.A
open Function (Bijective)
open Complex (exp)
open Module (finrank)

def w374916 : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), w483981 q → (∀ q' (c c' : ℝ), w483981 q' → w483981 fun z => q z + c * q' z + c') ∧ Continuous q ∧
  (∀ φ : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, w483981 (q ∘ φ)) ∧ (∀ (s : ℝ) v, w292380 q (s • v) = s ^ 2 * w292380 q v) ∧ (∀ b : w053045 g, (∀ l z, q (z + b l) = q z) → ∀ z, q z = q 0) ∧
  ∀ z v, ∃ a c : ℝ, ∀ s : ℝ, q (z + s • v) = q z + s * a + s ^ 2 * c
def w903294 : Prop := ∀ g b β, ∀ η ∈ w385834 (g := g) b β, η ≠ 0 → ∃ q, w483981 q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ w292380 q v) ∧
  ∀ v, w292380 q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), (∀ η' ∈ w385834 b β, ∀ z (s : ℂ), η' (z + s • v) = exp (s * a z + c * s ^ 2) * η' z) ∧
    ∀ z (s : ℂ), (s * a z + c * s ^ 2).re = q (z + s • v) - q z
theorem w270791 (h : w903294) : w989145 := fun g b β η m n => (h g b β η m n).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, fun v e => (d v e).imp fun _ => .imp fun _ => And.left⟩
def w400482 : Prop := ∀ g b β, ∀ η ∈ w385834 (g := g) b β, (∀ z, η z ≠ 0) → w483981 (fun z => Real.log ‖η z‖) ∧ ∀ v, w292380 (fun z => Real.log ‖η z‖) v = 0
def w028416 : Prop := w625077 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (h : E → ι → ℂ) (Q : Polynomial (v921748 ι)) (W : ℕ → E → ℂ), Differentiable ℂ h → (∀ i, Differentiable ℂ (W i)) →
  (∃ x, Q.map (eval (h x)) ≠ 0) → (∀ i x, Q.eval₂ (eval (h x)) (W i x) = 0) → ∃ i i', i < i' ∧ W i = W i'
def w642718 {t : ℕ} (n : ℕ) (s : Fin t → ℂ) : Prop := ∀ j, exp (n * s j) = 1

section hom
variable {M D : ℕ} {θ : w201436 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : v178736 θ B)
abbrev V := Fin H.g → ℂ
abbrev U := Fin H.t → ℂ
def w086616 (l : V H) (a : V H → U H) : Prop := ∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)
def v071449 (l : V H) (a : V H → U H) (b : V H → ℂ) : Prop := ∀ z u, H.Φ (z + l, u + a z) = exp (b z) • H.Φ (z, u)
def v463352 (p : V H × U H) : Prop := ∀ᶠ p' in 𝓝 p, (∃ c : ℂ, H.Φ p' = c • H.Φ p) → p' = p
def w119390 (p : V H × U H) : V H × U H := (H.φ p.1, (D : ℂ) • p.2)
def w760293 (p : V H × (Option (Fin H.t) → ℂ)) : Fin (M + 1) → ℂ := exp (p.2 none) • H.Φ (p.1, p.2 ∘ some)
def w344779 (i : Fin (M + 1)) (o : Option (Fin H.t)) : ℤ := o.elim 1 (H.χ i)
def w816339 (z : V H) : Prop := ∃ n : ℕ, 0 < n ∧ n • z ∈ w502884 H
variable (q : V H → ℝ) (κ : V H → Fin H.t → ℝ)
def w168633 (i : Fin (M + 1)) (z : V H) : ℝ := q z - ∑ j, H.χ i j * κ z j
def w492572 : Prop := w483981 q ∧ (∀ j, w483981 (κ · j)) ∧ (∀ l ∈ w502884 H, ∀ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), v071449 H l a b → ∀ z, q (z + l) = q z + (b z).re ∧ ∀ j, κ (z + l) j = κ z j + (a z j).re) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ w292380 (w168633 H q κ i) v) ∧ ∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < w292380 (w168633 H q κ i) v
def w352017 : Prop := w492572 H q κ ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧ (∀ v, w292380 q (H.φ v) = D * w292380 q v) ∧
  ∀ z u, ∃ c : ℂ, θ.v987712 (H.Φ (z, u)) = c • H.Φ (w119390 H (z, u)) ∧ ‖c‖ = Real.exp (D * q z - q (H.φ z))
variable (S : Set (Fin (M + 1) → ℂ)) (p₀ : V H × U H) (L : Submodule ℂ (V H × U H))
def v261831 : Prop := H.Φ p₀ ∈ θ.w946676 ∧ w667230 S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧ w486858 {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = finrank ℂ L + 1
def w657451 (L' : Submodule ℂ (V H)) (σ : V H →ₗ[ℂ] U H) {r : ℕ} (N : ℕ) (n m : Fin r → Fin H.t → ℤ) : Prop := 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ z u, (z, u) ∈ L ↔ z ∈ L' ∧ ∀ k, ∑ j, n k j * (u - σ z) j = 0) ∧ finrank ℂ L + r = finrank ℂ L' + H.t
end hom

def w740706 : Prop := ∀ M (T : Set (Fin (M + 1) → ℂ)), w065886 T = w430761 {x | ∃ y ∈ T, ∃ c : ℂ, x = exp c • y} \ {0} ∧ ∀ S, w667230 S → T ⊆ S → w065886 T ⊆ S
def w731612 : Prop := w301972 fun {_ _ θ B} H => w879484 H.basis (w344779 H) (w760293 H) ∧ Set.range (w760293 H) = {x | ∃ p, ∃ c : ℂ, c ≠ 0 ∧ x = c • H.Φ p} ∧ w430761 (Set.range (w760293 H)) = insert 0 B ∧
  dim (Set.range (w760293 H)) = H.g + H.t + 1 ∧ Differentiable ℂ H.Φ ∧ (∀ p, H.Φ p ≠ 0) ∧ (∀ l ∈ w502884 H, H.φ l ∈ w502884 H ∧ ∃ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), v071449 H l a b) ∧
  (∀ s, w642718 1 s → v071449 H 0 (fun _ => s) 0) ∧ (∀ k p, ∃ c : ℂ, c ≠ 0 ∧ θ.v987712^[k] (H.Φ p) = c • H.Φ ((w119390 H)^[k] p)) ∧ ∀ x ∈ θ.w946676, ∀ c : ℂ, c • x ∈ θ.w946676
def w141138 : Prop := w301972 fun H => (∃ p₀, (∀ᶠ p in 𝓝 p₀, v463352 H p) ∧ ∀ v (c : ℂ), fderiv ℂ H.Φ p₀ v = c • H.Φ p₀ → v = 0) ∧
  (∀ (w : U H) (c : ℂ), (∀ i, H.ϑ i ≠ 0 → ∑ j, H.χ i j * w j = c) → w = 0) ∧ Bijective H.φ ∧ Dense {z | ∀ i, H.ϑ i ≠ 0 → H.ϑ i z ≠ 0}
def w271314 : Prop := w291498 → w968467 → w535799 → w731612 → w141138
def w993993 : Prop := w301972 fun {_ D _ _} H => ∃ N > 0, ∀ l ∈ w502884 H, ∀ a : V H →ᵃ[ℂ] U H, w086616 H l a → (∃ b : V H →ᵃ[ℂ] ℂ, v071449 H l a b) ∧
  (∀ a' : V H →ᵃ[ℂ] U H, w086616 H l a' → ∃ s, w642718 N s ∧ ∀ z, a' z = a z + s) ∧ ∃ a' : V H →ᵃ[ℂ] U H, w086616 H (H.φ l) a' ∧ ∀ z, a' (H.φ z) = (D : ℂ) • a z
def w697032 : Prop := w731612 → w141138 → w993993
def w267122 : Prop := w301972 fun H => ∃ q κ, w492572 H q κ
def w551965 : Prop := w374916 → w903294 → w731612 → w141138 → w267122
def w327192 : Prop := w301972 fun {_ _ θ _} H => ∃ c : V H → ℂ, Differentiable ℂ c ∧ ∀ z, c z ≠ 0 ∧ ∀ u, θ.v987712 (H.Φ (z, u)) = c z • H.Φ (w119390 H (z, u))
def w306223 : Prop := w731612 → w141138 → w327192
def w959097 : Prop := w301972 fun H => ∃ q κ, w352017 H q κ
def w655224 : Prop := w374916 → w400482 → w731612 → w993993 → w267122 → w327192 → w959097
def w686965 : Prop := w301972 fun {_ D _ _} H => (∀ X : Set (V H), X.Nonempty → (∀ z ∈ X, ∀ l ∈ w502884 H, z + l ∈ X) → (∀ z, H.φ z ∈ X → z ∈ X) → Dense X) ∧
  (∀ m > 0, ∀ z, H.φ^[m] z = z → z = 0) ∧ ∀ z, H.φ z = (D : ℂ) • z → z = 0
def w622306 : Prop := w374916 → w141138 → w959097 → w686965
def w643685 : Prop := w301972 fun H => (∀ z (w : Fin H.t → ℝ) i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j) ∧ ∀ p, w488775 (w344779 H) (w760293 H) (H.Φ p)
def w898467 : Prop := w829697 → w731612 → w141138 → w327192 → w686965 → w643685
def w584895 : Prop := w829697 → w374916 → w731612 → w141138 → w959097 → w643685 → w022348
def w771909 : Prop := w301972 fun H => ∀ p, v463352 H p
def w729103 : Prop := w535799 → w731612 → w141138 → w686965 → w771909
def w564473 : Prop := w740706 → w711017 → w195121 → w705103 → w444517 → w731612 → w771909 → w771037
def w625614 : Prop := w301972 fun H => ∀ p₀, ∃ F : Set (V H × U H), F.Finite ∧ ∀ z u (c : ℂ), H.Φ (z, u) = c • H.Φ p₀ →
  ∃ l ∈ w502884 H, ∃ a : V H →ᵃ[ℂ] U H, w086616 H l a ∧ (z + l, u + a z) ∈ F
def w479112 : Prop := w487890 → w731612 → w643685 → w771909 → w625614
def w496329 : Prop := w301972 fun H => ∃ (β : V H →ₗ[ℝ] V H →ₗ[ℝ] U H) (ℓ : V H →ₗ[ℝ] U H) (A : V H →ₗ[ℝ] V H →ₗ[ℂ] U H), ∀ l ∈ w502884 H,
  w086616 H l (fun z => A l z + (β l l + ℓ l)) ∧ ∀ l' ∈ w502884 H, w086616 H 0 fun _ => β l l' + β l' l - A l l'
def w284513 : Prop := w731612 → w496329
def w090680 : Prop := w301972 fun {_ D _ _} H => ∃ α : V H → U H, (∀ j, w483981 (fun z => (α z j).re) ∧ w483981 fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ w502884 H, ∃ a : V H →ₗ[ℂ] U H, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ w502884 H, ∀ j, IsOfFinOrder (exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ n > 0, ∃ N > 0, ∀ z, n • z ∈ w502884 H → w642718 N (α (H.φ z) - (D : ℂ) • α z) ∧ ∀ l ∈ w502884 H, ∀ a : V H →ᵃ[ℂ] U H, w086616 H l a → w642718 N (α (z + l) - α z - a z)
def w263742 : Prop := w537072 → w731612 → w993993 → w686965 → w496329 → w090680
def w507692 : Prop := w537072 → w731612 → w141138 → w686965 → w625614 → w090680 → w384224
def w834008 : Prop := w301972 fun H => ∀ S p₀ L, v261831 H S p₀ L → ∃ L' σ r N, ∃ n m : Fin r → _, w657451 H L L' σ N n m
def w578726 : Prop := w740706 → w711017 → w230390 → w479791 → w731612 → w771037 → w834008
def w189009 (P : ∀ {M D : ℕ} {θ : w201436 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : v178736 θ B), V H × U H → Submodule ℂ (V H × U H) → Submodule ℂ (V H) →
    (V H →ₗ[ℂ] U H) → ∀ {r : ℕ}, (Fin r → Fin H.t → ℤ) → Prop) : Prop :=
  w301972 fun H => ∀ S p₀ L L' σ r N (n m : Fin r → _), v261831 H S p₀ L → w657451 H L L' σ N n m → P H p₀ L L' σ n
def w598703 : Prop := w189009 fun H p₀ _ L' σ _ n => dim (w065886 ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 ∧
  ∀ k, w123946 (fun x : L' × U H × ℂ => exp x.2.2 • H.Φ (p₀ + (x.1.1, x.2.1))) fun x => exp (∑ j, n k j * (x.2.1 - σ x.1) j)
def w890690 : Prop := w740706 → w711017 → w444517 → w731612 → w771037 → w598703
def w902030 : Prop := w301972 fun H => ∀ p₀ (L' : Submodule ℂ (V H)), dim (w065886 ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 →
  L'.restrictScalars ℝ ≤ .span ℝ ((L' : Set _) ∩ w502884 H)
def w007186 : Prop := w740706 → w711017 → w291498 → w275580 → w731612 → w771037 → w902030
def w810099 : Prop := w189009 fun {_ _ θ _} H p₀ L L' _ _ _ => ∀ z ∈ L', w816339 H z → ∃ u, (z, u) ∈ L ∧ ∀ s, ∀ N > 0, w642718 N s → H.Φ (p₀ + (z, u + s)) ∈ θ.w946676
def w663178 : Prop := w374916 → w028416 → w731612 → w384224 → w598703 → w810099
def w821732 : Prop := w291498 → w731612 → w834008 → w598703 → w902030 → w810099 → w825489
def w774911 : Prop := w711017 → w864606 → w968467 → w335732 → w832119
def w137162 : Prop := w487890 → w335732 → w731612 → w122920
def w284131 : Prop := w261321 → w535799 → w052633 → w207974 → w853529 → w188861 → w825489 → w511348

theorem all (w835748 : w261321) (dom : w390190) (w305675 : w829697) (rat : w275580) (conn : Z.w911734) (dim : w711017) (w979629 : w291498) (fact : w291498 → w195121) (w695023 : w291498 → w711017 → w705103) (w701077 : w291498 → w711017 → w444517)
    (w368920 : Z.w252930) (w955998 : Z.w252930 → w971083) (w395834 : w864606)
    (w263080 : w345837) (thm : w790912) (w016494 : w291498 → w636315) (w749805 : w487890) (w407061 : w131408) (w022620 : w537072) (w896664 : w230390) (char : w479791) (w518858 : w535799) (core : w811879) (w225675 : w876214) (w113447 : w697402)
    (w928911 : w532019) (w017286 : w261321 → w246454) (w065835 : w455935) (w708435 : w261321 → w811879 → w052633) (w255389 : w261321 → w390190 → w207974) (w337926 : w799556) (w713764 : w000310) (w770129 : w374916) 
    (w105579 : w374916 → w291498 → w903294) (triv : w374916 → w903294 → w400482) (root : w291498 → w028416)
    (zc : w740706) (cone : w864606 → w711017 → w731612) (w729444 : w271314) (grp : w697032) (w369883 : w551965) (w684624 : w306223) (w725154 : w655224) (w204568 : w622306) (hz : w898467) (w169446 : w584895) (w739387 : w729103) (rk : w564473)
    (w877959 : w479112) (w804643 : w284513) (w155686 : w263742) (pre : w507692) (w431410 : w578726) (w936508 : w890690) (w529914 : w007186) (w049529 : w663178) (w130284 : w821732) (w589918 : w774911)
    (w778044 : w137162) (conv : w284131) : w989145 ∧ w022348 ∧ w771037 ∧ w384224 ∧ w825489 ∧ w511348 ∧ w832119 ∧ w122920 ∧ w521412 := by
  have fact := fact w979629
  have w701077 := w701077 w979629 dim
  have w105579 := w105579 w770129 w979629
  have cone := cone w395834 dim
  have thm := thm dim w979629 fact w263080
  have w407061 := w407061 dim w979629 w701077 (w955998 w368920) thm (w016494 w979629) w749805 conn
  have w729444 := w729444 w979629 thm w518858 cone
  have grp := grp cone w729444
  have w684624 := w684624 cone w729444
  have w725154 := w725154 w770129 (triv w770129 w105579) cone grp (w369883 w770129 w105579 cone w729444) w684624
  have w204568 := w204568 w770129 w729444 w725154
  have hz := hz w305675 cone w729444 w684624 w204568
  have w739387 := w739387 w518858 cone w729444 w204568
  have rk := rk zc dim fact (w695023 w979629 dim) w701077 cone w739387
  have pre := pre w022620 cone w729444 w204568 (w877959 w749805 cone hz w739387) (w155686 w022620 cone grp w204568 (w804643 cone))
  have w936508 := w936508 zc dim w701077 cone rk
  have w130284 := w130284 w979629 cone (w431410 zc dim w896664 char cone rk) w936508 (w529914 zc dim w979629 rat cone rk) (w049529 w770129 (root w979629) cone pre w936508)
  exact ⟨w270791 w105579, w169446 w305675 w770129 cone w729444 w725154 hz, rk, pre, w130284, 
    conv w835748 w518858 (w708435 w835748 core) (w255389 w835748 dom) (w928911 w835748 dom w225675 w113447) (w065835 w835748 dom core (w017286 w835748)) w130284, w589918 dim w395834 thm w407061,
    w778044 w749805 w407061 cone, w713764 w337926⟩
end w957154.V
