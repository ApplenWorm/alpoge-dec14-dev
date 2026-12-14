import P.M97857

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w622321 (n₀ n₁ : ℕ) : 2 ∈ v673867 n₀ n₁ ∧ n₀ ∈ v673867 n₀ n₁ ∧ n₁ ∈ v673867 n₀ n₁ ∧
    2 * n₀ + n₁ - 1 ∈ v673867 n₀ n₁ ∧ 2 * n₀ + n₁ + 1 ∈ v673867 n₀ n₁ := by simp [v673867]

theorem w194980.swap {S : v088177} (D : w194980 k K S) (G : Fin S.g → ∀ w, Fin (dim S.g w) → K)
    (h : ∀ ν, ∀ w ∈ v673867 S.n₀ S.n₁, G ν w = D.G ν w) (hD : D.w619450) :
    w194980.w619450 { D with G := G } ∧ w194980.v952775 { D with G := G } = D.v952775 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := w622321 S.n₀ S.n₁
  have hc : w194980.v382616 { D with G := G } = D.v382616 := by
    funext ν
    simp only [w194980.v382616, h ν _ h1, h ν _ h2, h ν _ h3, h ν _ h4, h ν _ h5]
  refine ⟨⟨hD.low, hD.w236986, hD.branch, hD.w623496, hD.w253013, fun ν => ⟨(hD.cell ν).1, ?_, fun w hw => ?_⟩, hD.basis,
    hD.unit⟩, ?_⟩
  · rw [hc]; exact (hD.cell ν).2.1
  · show v359387 D.X w (G ν w)
    rw [h ν w hw]; exact (hD.cell ν).2.2 w hw
  · simp only [w194980.v952775, hc]

theorem v037641.w696245 {I k' : Type} [Field k'] {U : Filter I} {φ : I → k → k'} (h : w722995 U (B := fun _ => k') φ)
    (E : I → Subfield k') {S : v088177} (z : v037641 k S) (hz : ∀ᶠ i in U, (z.map (φ i)).v251885 (E i)) :
    z.v251885 (h.v865858 E) :=
  ⟨fun j => hz.mono fun _ x => x.1 j, fun a j => hz.mono fun _ x => x.2.1 a j, fun j => hz.mono fun _ x => x.2.2.1 j,
    fun j => hz.mono fun _ x => x.2.2.2.1 j, fun j => hz.mono fun _ x => x.2.2.2.2.1 j,
    fun a j => hz.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hz.mono fun _ x => x.2.2.2.2.2.2.1 a j, fun ν =>
    have hν := hz.mono fun _ x => x.2.2.2.2.2.2.2 ν
    ⟨hν.mono fun _ x => x.1, fun a j => hν.mono fun _ x => x.2.1 a j,
      fun a j => ⟨hν.mono fun _ x => (x.2.2.1 a j).1, hν.mono fun _ x => (x.2.2.1 a j).2⟩,
      fun a j => hν.mono fun _ x => x.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.1 a j,
      fun a j => hν.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.2.2 a j⟩⟩

variable {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k} {e : ∀ w, Fin (dim g w) → K}

theorem v414455.top (h : v414455 g n₀ n₁ N L z X b e) : v414455 g n₀ n₁ N N z X b e :=
  ⟨h.low, h.w236986, h.x, h.branch, h.ne, ⟨h.w253013.1.trans h.w253013.2, le_rfl⟩, h.basis⟩

theorem v414455.mono (h : v414455 g n₀ n₁ N L z X b e) {N' : ℕ} (hN : N ≤ N') : v414455 g n₀ n₁ N' L z X b e := by
  obtain ⟨j, l, l', h1, h2, h3⟩ := h.x
  refine ⟨h.low, h.w236986, ⟨j, l, l', h1.trans hN, h2.trans hN, h3⟩, h.branch, h.ne, ⟨h.w253013.1, h.w253013.2.trans hN⟩,
    fun w hw => ⟨(h.basis w hw).1, ?_⟩⟩
  obtain ⟨J, h4, h5⟩ := (h.basis w hw).2
  exact ⟨J, fun j => ⟨(h4 j).1.trans ⟨hN, hN, hN⟩, (h4 j).2⟩, h5⟩

theorem v414455.card (h : v414455 g n₀ n₁ N L z X b e) : v957260 X + s ≤ N := by
  have := h.w253013.1.trans h.w253013.2
  omega

theorem w576804 (h : v957260 X + s ≤ N) (m : ℕ) : w514595 X s m (N * m * N + N) ∧ ∀ L ≥ (N + 1) ^ 2, w514595 X s 1 L := by
  have h1 : s * m * v957260 X ≤ N * m * N := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h2 : s * v957260 X ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by unfold w514595; omega, fun L hL => ?_⟩
  unfold w514595
  nlinarith

def box {n : ℕ} (t : Fin (n + 1) × Fin (n + 1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![t.1, t.2]

theorem w664375 {n : ℕ} (m : Fin 2 →₀ ℕ) (h0 : m 0 ≤ n) (h1 : m 1 ≤ n) : ∃ t : Fin (n + 1) × Fin (n + 1), box t = m :=
  ⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), by ext j; fin_cases j <;> simp [box]⟩

theorem w480952 (hp : v010040.w110534) {F K : Type} [Field F] [Algebra F w687479] [Field K] [Algebra w687479 K] {n : ℕ}
    (C : w209440 F K n) {κ : Type} [Finite κ] (μ : κ → Fin 2 →₀ ℕ) :
    0 ≤ ht (fun t => C.G.coeff (μ t)) ∧ ht (fun t => C.G.coeff (μ t)) ≤ C.H :=
  hp.part.1 _ _ _ _ fun t => by
    by_cases h : C.G.coeff (μ t) = 0
    · exact .inl h
    · exact .inr (.inr ⟨⟨μ t, MvPolynomial.mem_support_iff.mpr h⟩, rfl⟩)

theorem w658758 (hp : v010040.w110534) {κ : Type} [Finite κ] (a : κ → w687479) (t : κ) : ht ![a t] ≤ ht a :=
  (hp.part.1 _ _ a _ fun j => .inr (.inr ⟨t, by fin_cases j; rfl⟩)).2

theorem w552000 (hp : v010040.w110534) {κ : Type} [Finite κ] (a : κ → w687479) : 0 ≤ ht a :=
  (hp.part.1 _ _ a a fun j => .inr (.inr ⟨j, rfl⟩)).1

theorem w399698 (C : ℝ) : ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), C ≤ i :=
  (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C) :)

theorem w977758.v248192 {I : Type} {U : Ultrafilter I} {k' : Type} {F : I → Type} [Field k'] [∀ i, Field (F i)]
    [∀ i, Algebra k' (F i)] {φ : I → k → k'} {Φ : ∀ i, K → F i} (h : w977758 U φ Φ) {r : ℕ} (c : Fin r → k)
    (f : Fin r → K) : ∀ᶠ i in U, Φ i (∑ j, c j • f j) = ∑ j, φ i (c j) • Φ i (f j) := by
  filter_upwards [h.hom.v201049 Finset.univ (fun j => algebraMap k K (c j)) f,
    eventually_all.mpr fun j => h.comm (c j)] with i h1 h2
  simp only [Algebra.smul_def, h1, h2]

end w439130.w893729.v999155
