module
public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem w411395 {M N : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : w935068 g M) (c' : w935068 g N)
    (h1 : ∀ j, ((c'.1 j : ℕ) : ℂ) / N = ((c.1 j : ℕ) : ℂ) / M)
    (h2 : ∀ j, ((c'.2 j : ℕ) : ℂ) / N = ((c.2 j : ℕ) : ℂ) / M) :
    w667951 N τ c' = w667951 M τ c := by
  unfold w667951 w304546
  simp only [h1, h2]

private theorem w685563 (g M : ℕ) : ∃ N, 2 ∣ N ∧ 0 < N ∧
    ∃ ι : w935068 g M → w935068 g N, Function.Injective ι ∧
      ∀ τ c, w667951 N τ (ι c) = w667951 M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_refl 2, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.1 j).elim0),
      fun c c' _ => Prod.ext (funext fun j => (c.1 j).elim0) (funext fun j => (c.1 j).elim0),
      fun τ c => w411395 τ c _ (fun j => (c.1 j).elim0) (fun j => (c.1 j).elim0)⟩
  · refine ⟨2 * M, dvd_mul_right 2 M, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), ?_, ?_⟩
    · intro c c' h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
      · have := congrArg Fin.val (congrFun h.1 j); simp only at this; omega
      · have := congrArg Fin.val (congrFun h.2 j); simp only at this; omega
    · intro τ c
      have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      refine w411395 τ c _ (fun j => ?_) (fun j => ?_) <;>
      · simp only
        push_cast
        field_simp

private theorem w509001 {σ τ : Type} (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ)
    (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  | single i k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

private theorem w278586 {σ τ : Type} {w : σ → ℕ} {w' : τ → ℕ}
    (f : σ → τ) (hw : ∀ i, w' (f i) = w i) {φ : MvPolynomial σ ℂ} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [w509001 w w' f hw, hφ (mem_support_iff.1 hd)]

private theorem w886553 {M N : ℕ} (ι : w935068 g M → w935068 g N)
    (hι : ∀ τ c, w667951 N τ (ι c) = w667951 M τ c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) :
    w593078 N τ (ι ∘ f) = w593078 M τ f := by
  unfold w593078 w424508
  simp only [Function.comp_apply, hι]

private def w678933 {N : ℕ} (σ : w935068 g N ≃ w935068 g N)
    (ζ : w935068 g N → ℂ) :
    MvPolynomial (w935068 g N ⊕ Frame g N) ℂ →ₐ[ℂ]
      MvPolynomial (w935068 g N ⊕ Frame g N) ℂ :=
  bind₁ (Sum.elim (fun c => C (ζ c) * X (Sum.inl (σ c)))
    (fun f => C (∏ s, ζ (f s)) * X (Sum.inr (fun s => σ (f s)))))

private theorem w696873 {N : ℕ} (σ : w935068 g N ≃ w935068 g N)
    (ζ : w935068 g N → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (w935068 g N ⊕ Frame g N) ℂ) :
    aeval (w167748 N τ) (w678933 σ ζ G) =
      aeval (Sum.elim (fun c => ζ c * w667951 N τ (σ c))
        (fun f => (∏ s, ζ (f s)) * w593078 N τ (fun s => σ (f s)))) G := by
  unfold w678933
  rw [aeval_bind₁]
  refine congrArg (fun v => aeval v G) (funext fun x => ?_)
  rcases x with c | f <;> simp [w167748]

private theorem w582635 (hF : w533910) (hC : w112939)
    (hV : w446463) (g N : ℕ) (hN2 : 2 ∣ N) (hN : 0 < N) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ {ι : Type} [Fintype ι]
      (G : ι → MvPolynomial (w935068 g N ⊕ Frame g N) ℂ),
      (∀ i, (G i).IsWeightedHomogeneous (w098135 g N) k) →
      LinearIndependent ℂ (fun i (τ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ}) =>
        aeval (w167748 N τ.1) (G i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  obtain ⟨L, hL, Φ, w404342, w170895, -, -⟩ := hF g N hN
  obtain ⟨ρ, hρ⟩ := hV g N hN2 hN L hL
  obtain ⟨w189078, w190810⟩ := hC g
  have : NeZero (8 * N ^ 2) := ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ hN.ne')⟩
  have : Fintype (rootsOfUnity (8 * N ^ 2) ℂ) := Fintype.ofFinite _
  let Y : ℝ := max 0 ρ
  have hY : 0 ≤ Y := le_max_left _ _
  let R : ℝ := Fintype.card (Equiv.Perm (w935068 g N) ×
    (w935068 g N → rootsOfUnity (8 * N ^ 2) ℂ))
  refine ⟨R * (|w189078| * Y + 1) ^ (g * (g + 1) / 2), ?_⟩
  intro k hk ι _ G hG hli
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨S, hS, w279961⟩ := w190810 (k * Y) (by positivity)
  let sub : (Equiv.Perm (w935068 g N) ×
      (w935068 g N → rootsOfUnity (8 * N ^ 2) ℂ)) →
      MvPolynomial (w935068 g N ⊕ Frame g N) ℂ →ₐ[ℂ]
        MvPolynomial (w935068 g N ⊕ Frame g N) ℂ :=
    fun q => w678933 q.1 (fun c => ((q.2 c : ℂˣ) : ℂ))
  let Λ : (ι → ℂ) →ₗ[ℂ] ((Equiv.Perm (w935068 g N) ×
      (w935068 g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S → ℂ) :=
    LinearMap.pi fun r => LinearMap.proj r.2.1 ∘ₗ Φ ∘ₗ (sub r.1).toLinearMap ∘ₗ
      Fintype.linearCombination ℂ G
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card ((Equiv.Perm (w935068 g N) ×
      (w935068 g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) < Fintype.card ι := by
    have h1 : |w189078 * (k * Y) + 1| ≤ (|w189078| * Y + 1) * k := by
      calc |w189078 * (k * Y) + 1| ≤ |w189078 * (k * Y)| + |1| := abs_add_le _ _
        _ = |w189078| * Y * k + 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * Y), abs_one]; ring
        _ ≤ (|w189078| * Y + 1) * k := by nlinarith [abs_nonneg w189078]
    have h2 : (S.card : ℝ) ≤
        (|w189078| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by
      calc (S.card : ℝ) ≤ (w189078 * (k * Y) + 1) ^ (g * (g + 1) / 2) := w279961
        _ ≤ |w189078 * (k * Y) + 1| ^ (g * (g + 1) / 2) := by
          rw [← abs_pow]; exact le_abs_self _
        _ ≤ ((|w189078| * Y + 1) * k) ^ (g * (g + 1) / 2) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
        _ = _ := mul_pow _ _ _
    have h3 : ((Fintype.card ((Equiv.Perm (w935068 g N) ×
        (w935068 g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) : ℕ) : ℝ) <
        Fintype.card ι := by
      rw [Fintype.card_prod, Fintype.card_coe]
      push_cast
      calc R * (S.card : ℝ) ≤ R * ((|w189078| * Y + 1) ^ (g * (g + 1) / 2) *
            (k : ℝ) ^ (g * (g + 1) / 2)) := by gcongr
        _ = R * (|w189078| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by ring
        _ < _ := hlt
    exact_mod_cast h3
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) (by simpa using hcard))
  rw [LinearMap.mem_ker] at hc
  set w400965 := Fintype.linearCombination ℂ G c with w161631
  have w736210 : w400965.IsWeightedHomogeneous (w098135 g N) k := by
    rw [w161631, Fintype.linearCombination_apply, ← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (hG i))
  have w441061 : ∀ q T (hT : T ∈ S), Φ (sub q w400965) T = 0 := fun q T hT => by
    simpa [Λ] using congrFun hc (q, ⟨T, hT⟩)
  have w307406 := hρ k w400965 hk w736210 (fun σ ζ hζ => by
    let q : Equiv.Perm (w935068 g N) ×
        (w935068 g N → rootsOfUnity (8 * N ^ 2) ℂ) :=
      (σ, fun c => rootsOfUnity.mkOfPowEq (ζ c) (hζ c))
    have hq : (fun c => ((q.2 c : ℂˣ) : ℂ)) = ζ :=
      funext fun c => rootsOfUnity.coe_mkOfPowEq _
    refine ⟨Φ (sub q w400965), fun T hT => ⟨w404342 _ _ hT, ?_⟩, fun τ hτ => ?_⟩
    · by_contra w592256
      push Not at w592256
      refine hT (w441061 q T (hS T (w404342 _ _ hT) ?_))
      calc (w051544 T : ℝ) ≤ ρ * k := w592256.le
        _ ≤ k * Y := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_max_right 0 ρ) (by positivity)
    · have := w170895 (sub q w400965) τ hτ
      simp only [sub, w696873, hq] at this
      exact this)
  rw [Fintype.linearIndependent_iff] at hli
  refine c0 (funext fun i => hli c (funext fun τ => ?_) i)
  have h := w307406 τ.1 τ.2
  rw [w161631, Fintype.linearCombination_apply, map_sum] at h
  simpa [map_smul] using h

public theorem w848714 : w137296 := by
  intro hF hC hV g M
  obtain ⟨N, hN2, hN, ι, hι, hθ⟩ := w685563 g M
  obtain ⟨K, hK⟩ := w582635 hF hC hV g N hN2 hN
  refine ⟨K, fun k hk s hs hli => ?_⟩
  let e : w935068 g M ⊕ Frame g M → w935068 g N ⊕ Frame g N :=
    Sum.map ι (fun f => ι ∘ f)
  have w107972 : ∀ τ, w167748 N τ ∘ e = w167748 M τ := fun τ => by
    funext x
    rcases x with c | f
    · simp [e, w167748, hθ]
    · simp [e, w167748, w886553 ι hθ]
  have hw : ∀ x, w098135 g N (e x) = w098135 g M x := fun x => by
    rcases x with c | f <;> rfl
  have h := hK k hk (ι := s) (fun G => rename e G.1)
    (fun G => w278586 e hw (hs G.1 G.2)) (by
      convert hli using 1
      funext G τ
      rw [aeval_rename, w107972])
  simpa [Fintype.card_coe] using h

end w439130.w611278
