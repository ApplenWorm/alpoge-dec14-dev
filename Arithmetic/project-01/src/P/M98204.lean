import P.M83924

set_option autoImplicit false
noncomputable section
namespace w957154.w664428
open MvPolynomial Filter Topology w848704 w957154.A w957154.w230289
open w957154.V (w430761 w728383 v261831 w816339)
section
variable {K M d : ℕ} (h : w201436 ℂ K d) (g : w201436 ℂ M d) (β : Fin (M + 1) → Fin (K + 1))
def w767388 (W : Set (w300491 K)) : Prop := ∃ A, (∃ x ∈ W, eval x A ≠ 0) ∧ ∀ x ∈ W, eval x A ≠ 0 → x ∘ β ∈ g.w946676 → x ∈ w430761 {x' ∈ W ∩ h.w946676 | x' ∘ β = x ∘ β}
variable {h}
def w892880 (G : w768333 h) (Z : Set (w962288 K G.M)) : Prop := G.H.v502029 ((· ∘ Sum.inr) '' Z) ∧ Maximal (fun Z' => w052667 Z' ∧ Z' ⊆ G.Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ (· ∘ Sum.inr) '' Z) Z
end
def w335149 (P : ∀ {K M d : ℕ}, w201436 ℂ K d → w201436 ℂ M d → (Fin (M + 1) → Fin (K + 1)) → Prop) : Prop :=
  ∀ K M d (h : w201436 ℂ K d) (g : w201436 ℂ M d) β, 2 ≤ d → (∀ x, h.v987712 x ∘ β = g.v987712 (x ∘ β)) → P h g β
def w299484 : Prop := w335149 fun h g β => ∀ W, w667230 W → w486858 h.w946676 W → w767388 h g β W
def Cone {ι : Type} (T : Set (ι → ℂ)) : Prop := ∀ x ∈ T, ∀ c : ℂ, c ≠ 0 → c • x ∈ T

def w675506 : Prop := ∀ A, w558847 fun f Y => w581559 A f Y → ∃ G : w768333 f, w534253 G.H ∧ ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) →
  ∃ n Z, w892880 G Z ∧ (· ∘ Sum.inl) '' Z = f.v987712^[n] '' Y ∧ ∃ p ∈ Z, eval p g ≠ 0
def w738074 : Prop := ∀ H, (∀ A n, W.w181230 H (W.v605318 A) n) → W.w906487 H → W.w460411 H → w675506
def w490548 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsDomain R] [Algebra ℂ A] [Algebra ℂ R] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R] (j : A →ₐ[ℂ] R),
  ∃ g : R, g ≠ 0 ∧ ∀ (P : Ideal R) (q : Ideal A), P.IsPrime → q.IsPrime → g ∉ P → RingHom.ker j ≤ q → q ≤ P.comap j → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap j = q
def w209953 : Prop := (∀ (ι : Type) [Fintype ι] (T : Set (ι → ℂ)) (w : Ideal (v921748 ι)), w.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) →
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ ∃ᶠ y in gen q, y ∈ T) ∧
  ∀ N (T : Set (w300491 N)), Cone T → ∀ x ∈ w430761 T, x ≠ 0 → ∃ S, w667230 S ∧ x ∈ S ∧ S ⊆ w430761 T ∧ w486858 T S
def w976268 : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : v921748 κ →ₐ[ℂ] R) (θ : κ → v921748 κ),
  φ.toRingHom.IsIntegral → (bind₁ θ : v921748 κ →ₐ[ℂ] v921748 κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → ∃ g : R, g ≠ 0 ∧ ∀ (T : Set (κ → ℂ)) (w : Ideal R),
    (∀ s ∈ T, w728383 (ev θ) s ∧ s ∈ w142202 (RingHom.ker j)) → w.IsPrime → g ∉ w → (∀ P, (∀ y ∈ T, eval y P = 0) → j P ∈ w) → ∀ a ∉ w,
      ∃ P : Ideal R, P.IsPrime ∧ a ∉ P ∧ w728383 (Ideal.comap φ) P ∧ ∀ Q, (∀ y ∈ T, eval y Q = 0) → j Q ∈ P
def w642604 : Prop := ∀ M D (θ : w201436 ℂ M D), 2 ≤ D → Cone θ.w946676 ∧ (∀ x ∈ θ.w946676, x ∈ w430761 {y | w728383 θ.v987712 y ∧ ∃ c : ℂ, c ≠ 0 ∧ y = c • x}) ∧
  ∀ n, (∀ x, θ.v987712^[n] x ∈ θ.w946676 ↔ x ∈ θ.w946676) ∧ ∃ θ' : w201436 ℂ M (D ^ n), θ'.v987712 = θ.v987712^[n] ∧ (0 < n → θ'.w946676 = θ.w946676)
def w716130 : Prop := ∀ N M D (g : w201436 ℂ N D) (θ : w201436 ℂ M D) (Δ : Set (w962288 N M)), 2 ≤ D → w052667 Δ → (∀ p ∈ Δ, Sum.elim (g.v987712 (p ∘ .inl)) (θ.v987712 (p ∘ .inr)) ∈ Δ) →
  ∀ y ∈ g.w946676, w486858 θ.w946676 {s | Sum.elim y s ∈ Δ}
def w091981 : Prop := w301972 fun H => Std H → (∀ p v (c : ℂ), fderiv ℂ H.Φ p v = c • H.Φ p → v = 0) ∧ ∃ 𝒟 : Set ((V.V H × V.U H) ≃ᵃ[ℂ] V.V H × V.U H), 𝒟.Countable ∧
  (∀ γ ∈ 𝒟, ∀ p, ∃ c : ℂ, H.Φ (γ p) = c • H.Φ p) ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ 𝒟, p' = γ p
def w829697 : Prop := V.w625077 fun E _ _ _ => ∀ (X : Set E) k, IsClosed X → IsClosed {q | ∃ L : Submodule ℂ E, Module.finrank ℂ L = k ∧ ∀ v ∈ L, q + v ∈ X}
def w278746 : Prop := w301972 fun H => Std H → ∀ S p, H.v502029 S → H.Φ p ∈ S → ∃ p₀ L, v261831 H S p₀ L ∧ p - p₀ ∈ L
def w756864 : Prop := w301972 fun H => ∀ (z z' : V.V H) L L', w816339 H z → w816339 H z' → T.w833697 H L → T.w833697 H L' → ∀ x, x - z ∈ L → x - z' ∈ L' → x ∈ closure {y | w816339 H y ∧ y - z ∈ L ∧ y - z' ∈ L'}
def w494673 : Prop := w301972 fun {_ _ θ _} H => ∀ S S' p₀ p₁ L L' p, v261831 H S p₀ L → v261831 H S' p₁ L' → p - p₀ ∈ L → p - p₁ ∈ L' → H.Φ p ∈ w430761 (θ.w946676 ∩ S ∩ S')
def w359980 : Prop := w301972 fun {_ _ θ B} H => Std H → w534253 H → ∀ S T, H.v502029 S → T ⊆ B → Cone T → (∀ x ∈ w430761 T, x ≠ 0 → x ∈ T) → w486858 θ.w946676 T →
  ∀ x ∈ S ∩ T, (∃ p, ∃ c : ℂ, x = c • H.Φ p) → x ∈ w430761 {y ∈ S ∩ T | w728383 θ.v987712 y}
def w191386 : Prop := w335149 fun {_ M _} h g β => ∀ G : w768333 h, (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → let Δ := w140197 ℂ M G.M ∩ w430761 ((· ∘ Sum.map β id) '' G.Γ)
  w052667 Δ ∧ (· ∘ Sum.inr) '' Δ ⊆ G.B ∧ ∀ p ∈ Δ, Sum.elim (g.v987712^[G.j] (p ∘ .inl)) (G.θ.v987712 (p ∘ .inr)) ∈ Δ
def w567335 : Prop := w335149 fun h g β => ∀ G : w768333 h, w534253 G.H → (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → ∃ a, (∃ p ∈ G.Γ, eval p a ≠ 0) ∧ ∀ Z, w892880 G Z → ∃ e, (∃ p ∈ Z, eval p e ≠ 0) ∧
  ∀ p ∈ Z, eval p (a * e) ≠ 0 → p ∘ .inl ∘ β ∈ g.w946676 → p ∘ .inl ∈ w430761 {x ∈ (· ∘ Sum.inl) '' Z ∩ h.w946676 | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}
def w557881 : Prop := w335149 fun {K _ _} h g β => ∀ L (Z : Set (w962288 K L)) a, w052667 Z → (∃ p ∈ Z, eval p a ≠ 0) → (∀ p ∈ Z, eval p a ≠ 0 → p ∘ .inl ∘ β ∈ g.w946676 →
  p ∘ .inl ∈ w430761 {x ∈ (· ∘ Sum.inl) '' Z ∩ h.w946676 | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}) → w767388 h g β ((· ∘ Sum.inl) '' Z)
def w549248 : Prop := w335149 fun h g β => ∀ W n, w667230 W → w767388 h g β (h.v987712^[n] '' W) → w767388 h g β W

theorem int (ex : w140175) (w942729 : P.w658972) (w785716 : w675506) (hs : w567335) (w080424 : w557881) (pu : w549248) : w299484 := by
  intro K M d h g β hd o W w D
  by_cases z : ∀ x ∈ W, x ∘ β = 0
  · exact ⟨1, w.1.2.1.imp fun _ m => ⟨m, by simp⟩, fun x m _ _ P q => D P (fun y n => q y ⟨n.symm, (z y n.2).trans (z x m).symm⟩) x m⟩
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, t, hG⟩ := w785716 A K d h W hd w (w942729 A K d h W hd w D)
  have it : ∀ n x, h.v987712^[n] x ∘ β = 0 → x ∘ β = 0 := fun n => by
    induction n with
    | zero => exact fun _ => id
    | succ n ih => exact fun x e => g.w721993 _ (congrFun ((o x).symm.trans (ih _ e)))
  obtain ⟨a, a0, ha⟩ := hs K M d h g β hd o G t (by
    obtain ⟨n, Z, m, e, -⟩ := hG 1 (G.hyp.2.2.1.1.2.1.imp fun _ m => ⟨m, by simp⟩)
    by_contra k
    refine z fun x hx => it n x ?_
    obtain ⟨p, q, r⟩ := e.ge ⟨x, hx, rfl⟩
    exact by_contra fun s => k ⟨p, m.2.1.2.1 q, fun u => s (r ▸ u)⟩)
  obtain ⟨n, Z, m, e, p, p1, p2⟩ := hG a a0
  obtain ⟨b, ⟨q, w087246, w105579⟩, hb⟩ := ha Z m
  refine pu K M d h g β hd o W n w (e ▸ w080424 K M d h g β hd o _ Z _ m.2.1.1 (by_contra fun k => ?_) hb)
  exact (m.2.1.1.1.2.2 a b fun y s => by_contra fun u => k ⟨y, s, u⟩).elim (fun u => p2 (u p p1)) fun u => w105579 (u q w087246)

end w957154.w664428
