module

public import P.M74226

@[expose] public section

open Filter
namespace w357961.w080701.w705737
section w209440
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V}
  {B : V → V → X} (symm : ∀ u v, B u v = B v u)
  (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (w381272 : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale w381272
theorem w243533 {u v : V} (hu : u ∈ P) (w573381 : v ∈ P) (h : LinearIndependent k ![u, v])
    {a : k} (ha : a ≠ 0) (b : k) : B (a • u + b • v) v = B u v := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, scale a u v ha]
  calc B (a • u + b • v) v = B (a • u + b • v) (b • v) := by
        rw [symm _ (b • v), scale b v _ hb, symm]
    _ = B (a • u) (b • v) := w381272 _ (P.smul_mem a hu) _ (P.smul_mem b w573381)
        ((LinearIndependent.pair_smul_smul_iff ha.isUnit (Ne.isUnit hb)).2 h)
    _ = B u v := by rw [scale a u _ ha, symm u (b • v), scale b v u hb, symm]
theorem w251882 {u v : V} (hu : u ∈ P) (w573381 : v ∈ P) (h : LinearIndependent k ![u, v])
    {a b c d : k} (ha : a ≠ 0) (det : a * d ≠ b * c) :
    B (a • u + b • v) (c • u + d • v) = B u v := by
  have hvx : LinearIndependent k ![v, a • u + b • v] := by
    simpa using (LinearIndependent.pair_add_smul_add_smul_iff (0 : k) 1 a b).2
      ⟨h, by simpa using ha.symm⟩
  have e : a • (c • u + d • v) = (a * d - b * c) • v + c • (a • u + b • v) := by module
  calc B (a • u + b • v) (c • u + d • v)
      = B ((a * d - b * c) • v + c • (a • u + b • v)) (a • u + b • v) := by
        rw [← e, scale a _ _ ha, symm]
    _ = B (a • u + b • v) v := by
        rw [w243533 symm scale w381272 w573381 (P.add_mem (P.smul_mem a hu) (P.smul_mem b w573381)) hvx
          (sub_ne_zero.mpr det) c, symm]
    _ = B u v := w243533 symm scale w381272 hu w573381 h ha b
theorem w593109 {u v u' v' : V} (hu : u ∈ P) (w573381 : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  have m : ∀ {x y z w : V}, Submodule.span k {x, y} = Submodule.span k {z, w} →
      ∃ a b c d : k, a • x + b • y = z ∧ c • x + d • y = w := fun {x y z w} hs => by
    have m := fun {q} (hq : q ∈ ({z, w} : Set V)) => Submodule.mem_span_pair.1
      (hs.ge (Submodule.subset_span hq) : q ∈ Submodule.span k {x, y})
    obtain ⟨⟨a, b, h₁⟩, c, d, h₂⟩ := And.intro (m (q := z) (by simp)) (m (q := w) (by simp))
    exact ⟨a, b, c, d, h₁, h₂⟩
  obtain ⟨a, b, c, d, rfl, rfl⟩ := m hs
  obtain ⟨α, β, γ, δ, hα, hγ⟩ := m hs.symm
  have det := ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).1
    ((LinearIndependent.pair_add_smul_add_smul_iff α β γ δ).1 (by rwa [hα, hγ])).1).2
  by_cases ha : a = 0
  · have hbc : b * c ≠ 0 := by simpa [ha] using det.symm
    rw [ha, zero_smul, zero_add, scale b v _ (left_ne_zero_of_mul hbc), symm v,
      w243533 symm scale w381272 hu w573381 h (right_ne_zero_of_mul hbc) d]
  · exact (w251882 symm scale w381272 hu w573381 h ha det).symm
end w209440
variable {p : ℕ} [Fact p.Prime] {u v : v954643 p} {φ ψ : w042895 p}
structure w196953 (u v : v954643 p) (φ ψ : w042895 p) : Prop where
  w342715 : w736061 p φ
  w217880 : w736061 p ψ
  w229978 : φ u ≠ 0
  w026792 : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0
theorem w196953.symm (h : w196953 u v φ ψ) : w196953 v u ψ φ :=
  ⟨h.w217880, h.w342715, h.w026792, h.w229978, h.eq₂, h.eq₁⟩
theorem w582228 {i j : ℕ} (h : i ≠ j) : w196953 (e p i) (e p j) (w864331 p i) (w864331 p j) :=
  ⟨w689043 i, w689043 j, by simp, by simp, by simp [h], by simp [Ne.symm h]⟩
theorem w918843 {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    w196953 (w924615 s) (w924615 t) (w953457 t) (w953457 s) :=
  ⟨w155416 t, w155416 s, fun h' => h (w559240.mp h').symm,
    fun h' => h (w559240.mp h'), w559240.mpr rfl, w559240.mpr rfl⟩
theorem w915949 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
theorem w402519 (c : ZMod p) : Submodule.span (ZMod p) {e p 0, e p 1} =
    Submodule.span (ZMod p) {w924615 c, w924615 OnePoint.infty} :=
  w915949 (e p 0) (e p 1) c
theorem w109831 (c : ZMod p) : Submodule.span (ZMod p) {w864331 p 0, w864331 p 1} =
    Submodule.span (ZMod p) {w953457 OnePoint.infty, w953457 c} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 0, by simp [w953457]⟩, ⟨c, -1, by simp [w953457]⟩, ⟨1, 0, by simp [w953457]⟩,
    ⟨c, -1, by simp [w953457, sub_eq_add_neg]⟩]
theorem w196953.w155074 (h : w196953 u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : w921064 p,
    g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ w246182 g (w864331 p 0) = φ ∧ w246182 g (w864331 p 1) = ψ := by
  obtain ⟨g, hg⟩ := w921064.w911203 (n := 2) ![u, v] ![φ, ψ]
    (fun i => by fin_cases i; exacts [h.w342715, h.w217880])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h.eq₁, h.eq₂])
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1, hg.1.2, hg.2.2⟩
theorem w989194 (h : LinearIndependent (ZMod p) ![u, v]) :
    ∃ φ ψ, w196953 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, hfin, hφ⟩ := w871280 (n := 2) ![u, v] h
  simp [Fin.forall_fin_two] at hφ
  exact ⟨φ 0, φ 1, ⟨hfin 0, hfin 1, by simp [hφ], by simp [hφ], hφ.1.2, hφ.2.1⟩, hφ.1.1, hφ.2.2⟩
theorem w212411 (hφ : w736061 p φ) (hψ : w736061 p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : ∃ u v, w196953 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨w, hw⟩ := w505824 (n := 2) ![φ, ψ] h
  simp [Fin.forall_fin_two] at hw
  exact ⟨w 0, w 1, ⟨hφ, hψ, by simp [hw], by simp [hw], hw.1.2, hw.2.1⟩, hw.1.1, hw.2.2⟩
theorem w990566 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  obtain rfl : s = 0 := by simpa [h, hx] using congrArg l hst
  simpa [hy] using hst
theorem w196953.v255836 (h : w196953 u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  w990566 φ h.w229978 (fun w573381 => h.w026792 (by rw [w573381, map_zero])) h.eq₁
theorem w196953.indep' (h : w196953 u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  w990566 (Module.Dual.eval (ZMod p) (v954643 p) u) h.w229978 h.w217880.1 h.eq₂
theorem w172931 (hφ : w736061 p φ) (hu : φ u ≠ 0) (w573381 : v ≠ 0) (h : φ v = 0) :
    ∃ ψ, w196953 u v φ ψ := by
  obtain ⟨_, ψ, hfr, _, _⟩ := w989194 (w990566 φ hu w573381 h)
  exact ⟨ψ, hφ, hfr.w217880, hu, hfr.w026792, h, hfr.eq₂⟩
theorem w562061 (hφ : w736061 p φ) (hu : φ u ≠ 0) (hψ : w736061 p ψ) (h : ψ u = 0) :
    ∃ v, w196953 u v φ ψ := by
  obtain ⟨_, v, hfr, _, _⟩ :=
    w212411 hφ hψ (w990566 (Module.Dual.eval (ZMod p) (v954643 p) u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, hfr.w026792, hfr.eq₁, h⟩
theorem w232407 (hφ : w736061 p φ) (hu : φ u ≠ 0) : ∃ v ψ, w196953 u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, w172931 hφ hu (v107074 n) hn⟩
theorem w194528 (hφ : w736061 p φ) : ∃ u, φ u ≠ 0 := by
  by_contra! hc
  exact hφ.1 (LinearMap.ext hc)
theorem w574513 (hu : u ≠ 0) : ∃ v φ ψ, w196953 u v φ ψ := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := w232407 (w689043 n) (u := u) hn
  exact ⟨v, _, ψ, h⟩
theorem w917310 (hφ : w736061 p φ) : ∃ u v ψ, w196953 u v φ ψ := by
  obtain ⟨u, hu⟩ := w194528 hφ
  exact ⟨u, w232407 hφ hu⟩
theorem w563071 (hφ : w736061 p φ) (w573381 : v ≠ 0) (h : φ v = 0) : ∃ u ψ, w196953 u v φ ψ := by
  obtain ⟨u, hu⟩ := w194528 hφ
  exact ⟨u, w172931 hφ hu w573381 h⟩
def w920708 (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (w042895 p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]
theorem w084357 {χ : w042895 p} (hχ : χ = 0 ∨ w736061 p χ) (hψ : w736061 p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', w736061 p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  obtain ⟨M, hM⟩ := v.support.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hχ.elim (fun h => .of_forall fun n => by simp [h]) (·.2)).and (hψ.2.and
      ((eventually_gt_atTop M).mono fun n hn =>
      Finsupp.notMem_support_iff.1 fun h => (hM h).not_gt hn)))
  refine ⟨N, fun n hn => ⟨(hN n hn).1, ψ + w864331 p n, ?_⟩⟩
  have h₁ : (ψ + w864331 p n) v ≠ 0 := by simpa [w864331, (hN n hn).2.2]
  refine ⟨⟨fun h₀ => h₁ (by rw [h₀, LinearMap.zero_apply]), ?_⟩, h₁, by simp [(hN n hn).2.1]⟩
  filter_upwards [hψ.2, eventually_gt_atTop n] with m hm hmn
  simp [hm, hmn.ne]
end w357961.w080701.w705737
