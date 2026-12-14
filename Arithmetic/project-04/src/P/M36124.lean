import P.M33250
import P.M85116
import P.M38823

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : v827334 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem w265260 {A : Subalgebra k K} {q : PrimeSpectrum A} {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 :=
  fun h => ht (by
    rw [show t = 0 from Subtype.ext h]
    exact q.asIdeal.zero_mem)

theorem w182292 (D : w001041 Y₀ Y g d b₀) :
    w553713 Y₀ Y g d b₀ 0 = Submodule.span (Y.w667821 0) (Set.range D.ν) := by
  rw [D.w711280 0]
  simp [Y.x_zero]

theorem w207941 (D : w001041 Y₀ Y g d b₀) :
    w334086 Y₀ Y g d b₀ 0 = Submodule.span (Y.w667821 0) (Set.range D.ω) := by
  rw [D.w513246 0]
  simp [Y.x_zero]

theorem w775903 [CharZero k] (hS : w192698 Y₀ Y g d n b₀) :
    ∃ (q : PrimeSpectrum (Y.w667821 0)) (v : Module.Basis (Fin (n + 1)) K (w849910 k K)),
      (∀ m, ∃ t : Y.w667821 0, t ∉ q.asIdeal ∧ (t : K) • v m ∈ w553713 Y₀ Y g d b₀ 0) ∧
      ∀ w ∈ w553713 Y₀ Y g d b₀ 0, ∀ m, v.repr w m ∈ Y.w461946 0 q := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Y.w667821 0)
  obtain ⟨z, a, l, hloc⟩ := hS.w391324 0 ⟨M, hM.isPrime⟩ hM
  obtain ⟨-, v, -, -, -, -, hgen, hreg⟩ :=
    w887870 hS.trdeg hloc
  exact ⟨_, v, hgen, hreg⟩

theorem w515369 [CharZero k] (hS : w192698 Y₀ Y g d n b₀)
    (D : w001041 Y₀ Y g d b₀) (E : Derivation k K K) :
    ∃ c : Fin D.R → K, ∑ i, c i • D.ν i = (E, 0) := by
  obtain ⟨q, v, hgen, -⟩ := w775903 hS
  have htop : Submodule.span K (Set.range D.ν) = ⊤ := by
    rw [eq_top_iff, ← v.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    obtain ⟨t, ht, htv⟩ := hgen m
    rw [w182292 D] at htv
    have h1 : (t : K) • v m ∈ Submodule.span K (Set.range D.ν) :=
      Submodule.span_le_restrictScalars (Y.w667821 0) K _ htv
    have h2 := Submodule.smul_mem _ (t : K)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (w265260 ht), one_smul] at h2
  have hE : ((E, 0) : w849910 k K) ∈ Submodule.span K (Set.range D.ν) := htop ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun K).1 hE

theorem w725007 [CharZero k] (hS : w192698 Y₀ Y g d n b₀) (D : w001041 Y₀ Y g d b₀)
    (w : w849910 k K) (hw : ∀ a, D.ω a w = 0) : w = 0 := by
  classical
  obtain ⟨q, v, -, hreg⟩ := w775903 hS
  have hden : ∀ i m, ∃ s : Y.w667821 0, s ∉ q.asIdeal ∧ (s : K) * v.repr (D.ν i) m ∈ Y.w667821 0 :=
    fun i m => hreg _ (by rw [w182292 D]; exact Submodule.subset_span ⟨i, rfl⟩) m
  choose σ hσ w751958 using hden
  have w441061 : Submodule.span K (Set.range D.ω) ≤
      LinearMap.ker (Module.Dual.eval K (w849910 k K) w) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [hw a]
  refine v.ext_elem_iff.2 fun m => ?_
  let S : Y.w667821 0 := ∏ i, σ i m
  have w641307 : S ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hσ i m hi
  have hSK : (S : K) = ∏ i, (σ i m : K) := map_prod (Y.w667821 0).val _ _
  have hφ : (S : K) • v.coord m ∈ w334086 Y₀ Y g d b₀ 0 := by
    change ∀ w' ∈ w553713 Y₀ Y g d b₀ 0, ((S : K) • v.coord m) w' ∈ Y.w667821 0
    intro w' hw'
    rw [w182292 D] at hw'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.w667821 0)).1 hw'
    simp only [Subalgebra.smul_def, map_sum, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul]
    refine sum_mem fun i _ => ?_
    have hsplit : (S : K) = (σ i m : K) * ∏ i' ∈ Finset.univ.erase i, (σ i' m : K) := by
      rw [hSK]
      exact (Finset.mul_prod_erase _ (fun i' => (σ i' m : K)) (Finset.mem_univ i)).symm
    have : (c i : K) * ((S : K) * v.repr (D.ν i) m) =
        (c i : K) * (∏ i' ∈ Finset.univ.erase i, (σ i' m : K)) *
          ((σ i m : K) * v.repr (D.ν i) m) := by
      rw [hsplit]
      ring
    rw [this]
    exact mul_mem (mul_mem (c i).2 (prod_mem fun i' _ => (σ i' m).2)) (w751958 i m)
  have w285175 : (S : K) • v.coord m ∈ Submodule.span K (Set.range D.ω) :=
    Submodule.span_le_restrictScalars (Y.w667821 0) K _ (by rw [← w207941 D]; exact hφ)
  have h0 := w441061 w285175
  rw [LinearMap.mem_ker, Module.Dual.eval_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h0
  simpa using (mul_eq_zero.1 h0).resolve_left (w265260 w641307)

theorem w749850 [CharZero k] (hS : w192698 Y₀ Y g d n b₀) (D : w001041 Y₀ Y g d b₀)
    (E : Fin n → Derivation k K K) (hE : LinearIndependent K E) :
    ∃ α, v015178 (w137285 (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E)
      α ≠ 0 := by
  let L : w849910 k K →ₗ[K] (Fin D.P → K) := LinearMap.pi fun a => D.ω a
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact w725007 hS D w fun a => congrFun hw a
  have hrows : LinearIndependent K (w368945 E) := by
    have w990265 :
        (fun j => ((E j, 0) : w849910 k K)) = LinearMap.inl K (Derivation k K K) K ∘ E := by
      funext j
      simp
    unfold w368945
    rw [linearIndependent_finCons]
    refine ⟨w990265 ▸ hE.map' (LinearMap.inl K (Derivation k K K) K) Submodule.ker_inl, ?_⟩
    intro h
    have hle : Submodule.span K (Set.range fun j => ((E j, 0) : w849910 k K)) ≤
        LinearMap.range (LinearMap.inl K (Derivation k K K) K) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨E j, rfl⟩
    obtain ⟨y, hy⟩ := hle h
    simpa using congrArg Prod.snd hy
  have hB : w137285 (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E =
      L ∘ w368945 E := by
    funext i a
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [w137285, w368945, L]
  rw [hB]
  exact w887466 _ (hrows.map' L hL)

theorem w775029 {b₁ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.w667821 b)} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    {O : ValuationSubring K} (hb : Y₀.w667821 b₁ ≤ Y.w667821 b)
    (hch : ∀ w ∈ Y.w667821 b, w ∈ O) (w457859 : ∀ w ∈ Y.w461946 b q, w ∈ O)
    (hloc : w182612 Y₀ Y g d b₁ b q z a l) (hoff : w193029 g d Y₀.x O) (m : Fin n)
    (hm : 0 < a m) : O.valuation (z m) = 1 := by
  have w597482 : ∀ i, Y₀.x i / Y₀.x b₁ ∈ O := fun i => hch _ (hb (w834210 Y₀ b₁ i))
  obtain ⟨l', hl'⟩ := hoff b₁ (Y₀.x_ne b₁) w597482
  have hz : ∀ i, z i ∈ O := fun i => w457859 _ (hloc.1 i).1
  have w452736 : ∏ i, z i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hloc.1 i).2.1
  have hquot : aeval Y₀.x (g l') / Y₀.x b₁ ^ d / ∏ i, z i ^ a i ∈ O := w457859 _ (hloc.2.2.2.2 l')
  have hsplit : ∏ i, z i ^ a i =
      z m * (z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    exact (Finset.mul_prod_erase _ (fun i => z i ^ a i) (Finset.mem_univ m)).symm
  have w220781 : z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i ∈ O :=
    mul_mem (pow_mem (hz m) _) (prod_mem fun i _ => pow_mem (hz i) _)
  have h1 : O.valuation (∏ i, z i ^ a i) ≤ O.valuation (z m) := by
    rw [hsplit, map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 w220781)
  have h2 : O.valuation (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) ≤ O.valuation (∏ i, z i ^ a i) := by
    rw [← div_mul_cancel₀ (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) w452736, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hquot)
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hz m)) (hl'.trans (h2.trans h1))

theorem w877275 (D : w001041 Y₀ Y g d b₀) {b : Fin (Y.M + 1)} {O : ValuationSubring K}
    (hch : ∀ w ∈ Y.w667821 b, w ∈ O) {w : w849910 k K} {t : Y.w667821 b}
    (ht : O.valuation (t : K) = 1) (w895881 : (t : K) • w ∈ w553713 Y₀ Y g d b₀ b) (a' : Fin D.P) :
    ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w ∈ O := by
  have hω : (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a' ∈ w334086 Y₀ Y g d b₀ b := by
    rw [D.w513246 b]
    exact Submodule.subset_span ⟨a', rfl⟩
  have h1 : ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') ((t : K) • w) ∈ Y.w667821 b :=
    (show ∀ w' ∈ w553713 Y₀ Y g d b₀ b, ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w' ∈ Y.w667821 b from hω)
      _ w895881
  rw [map_smul, smul_eq_mul] at h1
  have w846707 : (t : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  have hti : (t : K)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, ht, inv_one]
  rw [← inv_mul_cancel_left₀ w846707 (((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w)]
  exact mul_mem hti (hch _ h1)

theorem w067511 [CharZero k] (hS : w192698 Y₀ Y g d n b₀) (D : w001041 Y₀ Y g d b₀) :
    w446186 Y₀ Y g d n ((n + 1) * (D.kf + 1)) (fun a => (D.ω a).comp (LinearMap.inl K _ _))
      (fun a => D.ω a (0, 1)) := by
  classical
  refine ⟨fun E hE => w749850 hS D E hE, ?_⟩
  intro O hO b hb
  have hch : ∀ w ∈ Y.w667821 b, w ∈ O := fun w hw => w256795 hO hb hw
  obtain ⟨q, w780477, hq⟩ := w109721 hch
  have w457859 : ∀ w ∈ Y.w461946 b q, w ∈ O := fun w hw => w937872 hch hq hw
  obtain ⟨z, a, l, hloc⟩ := hS.w391324 b q w780477
  obtain ⟨F, v, -, -, w573381, w430188, hgen, -⟩ :=
    w887870 hS.trdeg hloc
  have hu0 : ∀ m, ∃ u : K, (u = z m ∨ u = z m + 1) ∧ u ≠ 0 ∧ u ∈ Y.w461946 b q ∧
      u⁻¹ ∈ Y.w461946 b q := fun m => w187898 (hloc.1 m).1
  choose u hu using hu0
  refine ⟨fun m => if 0 < a m then z m else u m, fun i => ?_, fun α => ?_⟩
  · by_cases hi : 0 < a i
    · simp only [hi, ite_true]
      exact ⟨(hloc.1 i).2.1, fun hoff =>
        w775029 (hS.w188066 b) hch w457859 hloc hoff i hi⟩
    · simp only [hi, ite_false]
      exact ⟨(hu i).2.1, fun _ =>
        w078899 (w457859 _ (hu i).2.2.1) (w457859 _ (hu i).2.2.2) (hu i).2.1⟩
  · let W : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun m c => ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω (α c)) (v m)
    have w214008 : W.det ∈ O := by
      have hmem : ∀ m c, W m c ∈ O := by
        intro m c
        obtain ⟨t, ht, htv⟩ := hgen m
        exact w877275 D hch (hq t ht) htv (α c)
      let W' : Matrix (Fin (n + 1)) (Fin (n + 1)) O := Matrix.of fun m c => ⟨W m c, hmem m c⟩
      have w557112 : W.det = O.subtype W'.det := by
        rw [RingHom.map_det]
        rfl
      rw [w557112]
      exact (W'.det).2
    refine ⟨(∏ m, if 0 < a m then 1 else u m) * W.det, mul_mem (prod_mem fun m _ => ?_) w214008,
      fun E => ?_⟩
    · split_ifs
      · exact one_mem O
      · exact w457859 _ (hu m).2.2.1
    · have h0 : v 0 = (0, 1) := by
        rw [w573381]
        rfl
      rw [w477934 v D.ω E α, w122376 v h0 E]
      have w908846 : (Matrix.of fun j m => v.repr (E j, 0) m.succ) =
          Matrix.of fun j m => E j (z m) / w112940 z a m := by
        ext j m
        simp [(w430188 (E j) 0).2 m]
      rw [w908846, w179630 E z (w112940 z a) (fun m => if 0 < a m then z m else u m)
        (fun m => if 0 < a m then 1 else u m) ?_]
      · have hW : (Matrix.of fun m c => D.ω (α c) (v m)) = (Y.x b ^ (D.kf + 1)) • W := by
          ext m c
          simp [W, mul_inv_cancel_left₀ (pow_ne_zero _ (Y.x_ne b))]
        rw [hW, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm (D.kf + 1)]
        ring
      · intro j m
        by_cases hm : 0 < a m
        · simp [w112940, hm]
        · have hum := (hu m).2.1
          have hE : E j (u m) = E j (z m) := by
            rcases (hu m).1 with h | h <;> simp [h]
          simp only [w112940, hm, ite_false, div_one]
          rw [div_mul_cancel₀ _ hum, hE]

end w439130.w772194.v795747.w337283
