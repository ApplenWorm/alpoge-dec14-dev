import P.M91603

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

variable {M : ℕ}
abbrev w181893 (𝒥 : w007973 g r M) := v297605 (g + r) ⊕ w247873 g r M ⊕ Fin 𝒥.n
abbrev w016332 (G ω : ℕ) := Bool × Option (Fin ω) × v297605 G
abbrev w524132 (𝒥 : w007973 g r M) (n ω : ℕ) := (w181893 𝒥 ⊕ w016332 (g + r) ω) ⊕ (Fin n × w181893 𝒥) ⊕ Fin ω ⊕ (Fin n × w247873 g r M)
def v957874 {𝒥 : w007973 g r M} {n ω : ℕ} (x : w524132 𝒥 n ω → ℂ) (ε : Bool) : w300491 (g + r) := Matrix.of fun i j =>
  x (inl (inr (ε, none, (i, j)))) + ∑ s, x (inr (inr (inl s))) * x (inl (inr (ε, some s, (i, j))))
structure Germ {𝔲 : Sub r} (D : v974137 g r M 𝔲) (𝔮 : Lie (g + r)) (p : w300491 (g + r)) (K : Subfield ℂ) (𝒥 : w007973 g r M)
    (z ω : ℕ) {u : ℕ} (S : Fin u → w599178 r ℚ) (T : w300491 (g + r)) (x : w524132 𝒥 (z + u) ω → ℂ) : Prop where
  adm : w668408 𝔮 T
  mem : T ∈ 𝒥.Ω
  loc : T ∈ D.v807956 F.w340002 p
  val : ∀ k, x (inl (inl k)) = 𝒥.η T k
  rel : T * v957874 x true = v957874 x false
  det : (v957874 x true).det ≠ 0
  tan : ∀ P, Over K P → eval (fun k => x (inl k)) P = 0 → ∀ j,
    ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0
  w518041 : ∀ j, ∃ Δ : w300491 (g + r), Δ.IsSymm ∧ ∀ k, x (inr (inl (j, k))) = v680926 𝒥.η T Δ k
  w255345 : ∀ i k, x (inr (inl (Fin.natAdd z i, inr (inl k)))) =
    ((w827376 (S i) k - w827376 (S i) 𝒥.c₀ : ℚ) : ℂ) * x (inl (inl (inr (inl k))))
  inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0
  min : ∀ 𝒳 : Set (Set (w300491 (g + r))), 𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, w496948 𝔩 T ∧ X = v460018 𝔩 T) →
    (∀ T' ∈ w982834 g r, co M T' 𝒥.c₀ ≠ 0 →
      (∀ f, w682469 K f → f (F.v343061 (co M) 𝒥.c₀ T) = 0 → f (F.v343061 (co M) 𝒥.c₀ T') = 0) → T' ∈ ⋃₀ 𝒳) →
    ∃ X ∈ 𝒳, T ∈ X ∧ ∀ 𝔩, w496948 𝔩 T → X ⊆ v460018 𝔩 T → ω ≤ w457948 (𝔩 ⊓ w240665 𝔲 T) T

theorem w559613 (w747348 : w971503) (𝒥 : w007973 g r M) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : E → w989181 (g + r)} {w : E}
    (hB : AnalyticAt ℂ B w) (h : ∀ᶠ s in 𝓝 w, Matrix.of (B s) ∈ 𝒥.Ω) (k : w181893 𝒥) :
    AnalyticAt ℂ (fun s => 𝒥.η (Matrix.of (B s)) k) w ∧ ∀ y, HasDerivAt (fun t : ℂ => 𝒥.η (Matrix.of (B (w + t • y))) k)
      (v680926 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w y)) k) 0 := by
  obtain ⟨m1, w066881, -, ψ, a1, a2⟩ := 𝒥.op _ h.self_of_nhds
  have hm := h.mono fun s hs => (𝒥.op _ hs).1
  obtain ⟨Ψ, p1, p2⟩ : ∃ Ψ : w989181 (g + r) → ℂ, AnalyticAt ℂ Ψ (B w) ∧
      ∀ᶠ T' : w300491 (g + r) in 𝓝[w982834 g r] (Matrix.of (B w)), 𝒥.η T' k = Ψ T' := by
    rcases k with k | k | k
    · exact ⟨fun T' => T' k.1 k.2, analyticAt_pi_iff.1 (analyticAt_pi_iff.1
        (analyticAt_id : AnalyticAt ℂ (fun (T' : w989181 (g + r)) i j => T' i j) (B w)) k.1) k.2,
        Eventually.of_forall fun _ => rfl⟩
    · exact ⟨_, w569780 w747348 m1 w066881 k, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨fun T' => ψ T' k, analyticAt_pi_iff.1 a1 k, a2.mono fun T' e => congrFun e k⟩
  have t : Tendsto (fun s => Matrix.of (B s)) (𝓝 w) (𝓝[w982834 g r] (Matrix.of (B w))) :=
    tendsto_nhdsWithin_iff.2 ⟨hB.continuousAt, hm⟩
  have e : (fun s => 𝒥.η (Matrix.of (B s)) k) =ᶠ[𝓝 w] Ψ ∘ B := t.eventually p2
  have w464246 := (p1.comp hB).congr e.symm
  refine ⟨w464246, fun y => ?_⟩
  have e2 : (fun t : ℂ => 𝒥.η (Matrix.of (B w) + t • Matrix.of (fderiv ℂ B w y)) k) =ᶠ[𝓝 0]
      fun t => Ψ (B w + t • fderiv ℂ B w y) :=
    (w815954 m1 (w182555 hB.differentiableAt (hm.mono fun _ a => a.1) y)).eventually p2
  rw [v680926, e2.deriv_eq, (w884366 p1.differentiableAt _).deriv]
  have := w884366 w464246.differentiableAt y
  rwa [e.fderiv_eq, fderiv_comp w p1.differentiableAt hB.differentiableAt] at this

theorem w505147 (G : w486896) (l : w326116) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {γ : w467740 (g + r)} (hγ : w419489 γ)
    {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : (∃ 𝔩 T', w496948 𝔩 T' ∧ v089970 γ.1 '' v460018 (w240665 𝔲 T) T = v460018 𝔩 T') ∧
    (T ∈ v089970 γ.1 '' v460018 (w240665 𝔲 T) T → v089970 γ.1 '' v460018 (w240665 𝔲 T) T ⊆ v460018 (w240665 𝔲 T) T) := by
  have A := (((l.w556812 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨t1, t2, w823203, w748634⟩ := (w120770 G l hγ (w905032 G l hγ 𝔲 hT)).2.2 T hT
  refine ⟨⟨_, _, t1 (A.w831843 l), w823203⟩, fun h => ?_⟩
  rw [w823203] at h ⊢
  have A' := (t2 A).w784722.1 h
  rw [← (t2 A).w898133 A']
  refine ((l.w077218 g r _ T (A'.w831843 l)).2.2.2.1 _ (A.w831843 l)).2.2.2.1.2 ?_
  rw [(t2 A).w796677 l A', w748634]
  exact w177861 (le_inf (sup_le (A'.w731507 l) le_sup_right) le_rfl) T

def w694770 : Prop := ∀ {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}, w767388 g M c 𝒯 →
  ∀ {𝔲 : Sub r} {D : v974137 g r M 𝔲}, D.Spec → ∀ {𝔮 : Lie (g + r)}, v482476 g 𝔲 ≤ 𝔮 → ∀ {𝒮 : Set (w007973 g r M)},
    (∀ T ∈ w982834 g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω) → ∀ {u : ℕ} {S : Fin u → w599178 r ℚ}, (∀ i, S i ∈ 𝔲) →
    (∀ a : Fin u → ℂ, ∑ i, a i • v708981 (w343542 (S i)) = 0 → ∀ i, a i = 0) → ∀ {p : w300491 (g + r)}, w668408 𝔮 p →
      ∃ 𝒥 ∈ 𝒮, ∃ ω ∈ Set.Iic (w457948 𝔮 p), ∃ T x, Germ D 𝔮 p 𝒥.k₀ 𝒥 (D.w627172 p) ω S T x
end w228282
