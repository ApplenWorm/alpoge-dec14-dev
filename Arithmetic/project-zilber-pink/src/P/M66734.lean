import P.M85016
import P.M12435
import P.M35441

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w002806
open Matrix Finset v747052 w581521.L w581521.Top.U Polynomial NumberField Filter
open W (w039537 w093127 w137743 v699051 w748115 Pair w921278)
open w926680 (w770535 w704127 w175548)
open E.w344946 (v325187 w327887 v574918 w974190)
variable {F : Type} [Field F] [NumberField F] {b c d m Q i j : ℕ} {A : Matrix (Fin b) (Fin c) F}
variable (Q i A) in
def w109292 : Prop := ∀ u v, (Q : F) ^ i * A u v ∈ integralClosure ℤ F
theorem w109292.mul {B : Matrix (Fin c) (Fin d) F} (h : w109292 Q i A) (k : w109292 Q j B) : w109292 Q (i + j) (A * B) := fun u v => by
  rw [mul_apply, mul_sum]
  exact sum_mem fun l _ => by rw [pow_add, mul_mul_mul_comm]; exact mul_mem (h u l) (k l v)
theorem w109292.w371417 {ρ : Fin b → w427199 m ℚ} (h : w109292 Q i A) (k : ∀ l, w109292 Q j (w246276 F (ρ l))) (l) : w109292 Q (i + j) (w371417 F ρ (Aᵀ l)) := fun u v => by
  rw [w298797, Matrix.sum_apply, mul_sum]
  exact sum_mem fun l' _ => by rw [pow_add, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm]; exact mul_mem (h l' l) (k l' u v)
theorem w149618 {A : Matrix (Fin b) (Fin c) ℚ} (h : ∀ u v, (A u v).den ∣ Q ^ i) : w109292 Q i (w246276 F A) := fun u v => by
  obtain ⟨k, e⟩ := h u v
  rw [← Nat.cast_pow, e, mul_comm _ k, Nat.cast_mul, mul_assoc, show (_ : F) * w246276 F A u v = ((A u v).num : ℤ) by
    rw [← Rat.cast_intCast, ← Rat.den_mul_eq_num, Rat.cast_mul, Rat.cast_natCast]; rfl]
  exact mul_mem (natCast_mem _ _) (intCast_mem _ _)
theorem w109292.v159054 (h : w109292 Q i A) (u v) : ((Q ^ i : ℕ) : ℚ) * A.map (w205635 F) u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (h u v))
  exact Subring.mem_bot.2 ⟨z, e.trans (by rw [← Nat.cast_pow, ← Rat.cast_natCast]; exact pm _ _ _)⟩
theorem w109292.w807418 {L : w148367 b} {η : w427199 b F} {P : Matrix (Fin b) (Fin m) F} (l : v574918 L η P) (h : w109292 Q i A) {B : Matrix (Fin m) (Fin c) ℚ}
    (e : P * w246276 F B = η * A) (u v) :
    ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨Z, k⟩ := l.w042993 (of fun u v => ⟨_, h u v⟩)
  exact Subring.mem_bot.2 ⟨Z u v, congrFun₂ (l.w376731 (B := ((Q ^ i : ℕ) : ℚ) • B) (k.trans (by
    rw [show w246276 F (_ • B) = (Q : F) ^ i • w246276 F B from Matrix.ext fun _ _ => by simp [w246276], Matrix.mul_smul, e, ← Matrix.mul_smul]; rfl))) u v⟩
theorem w485833 (A : Matrix (Fin b) (Fin c) ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem w603000 {A : w427199 b ℝ} {S : Matrix (Fin c) (Fin b) ℝ} {x : ℝ} (h : S * A = x • S) (n : S ≠ 0) : ∃ v ≠ 0, A *ᵥ v = x • v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 n
  obtain ⟨v, a, e⟩ := exists_mulVec_eq_zero_iff.2 (exists_vecMul_eq_zero_iff.1 ⟨S u, hu, (congrFun (show S * (A - x • (1 : w427199 b ℝ)) = 0 by
    rw [Matrix.mul_sub, h, Matrix.mul_smul, Matrix.mul_one, sub_self]) u :)⟩)
  exact ⟨v, a, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e⟩
theorem w110703 {ω : F →+* w427199 b ℚ} (i : Function.Injective ω) {w : F} {Z : w427199 b ℤ} (e : w692049.w277309 Z = ω w) : IsIntegral ℤ w :=
  ⟨Z.charpoly, Z.charpoly_monic, i (by
    rw [map_zero, ← map_zero (Int.castRingHom ℚ).mapMatrix, ← Z.aeval_self_charpoly]
    exact (aeval_algHom_apply ω.toIntAlgHom w _).symm.trans ((congrArg (aeval · Z.charpoly) e.symm).trans
      (aeval_algHom_apply (Int.castRingHom ℚ).mapMatrix.toIntAlgHom Z _)))⟩
theorem w460173 (τ : F →+* ℝ) (h : A ≠ 0) : A.map τ ≠ 0 := fun e => h (Matrix.ext fun u v => (map_eq_zero τ).1 (congrFun₂ e u v))
theorem w175459 (τ : F →+* ℝ) (f : F) : (f • A).map τ = τ f • A.map τ := Matrix.ext fun _ _ => map_mul τ _ _

theorem w744003 (w708359 : w175548) (w261767 : w040726) : w506671 := fun D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀ w996675 pos n => by
  have p := w996675.pair.1
  obtain ⟨s₀, -, -, h₀⟩ := w996675.cut.w996675
  have f₀ := fun i => (w996675.cut.inv i).2.2.2
  have w986238 := fun i => (p.inv i).2.2.2.2.2.1
  obtain ⟨q, q0, hq⟩ := w277343 p h₀ f₀
  obtain ⟨B, hB⟩ := w181772 p pos w996675.w051283 s₀.1
  obtain ⟨Z₀, w512847⟩ := Algebra.adjoin_mem_exists_aeval _ _ p.cm.2.2.2.2.2.1
  obtain ⟨N, ⟨⟨n1, w570428⟩, w074350, w809400⟩, w888237, w539055, w892391⟩ := ((((eventually_all.2 fun k => w485833 (ρ₀ k)).and (eventually_all.2 fun k => w485833 (B k))).and
    ((eventually_all.2 fun k => w485833 (e₀ k)).and (w485833 w652736))).and ((w485833 w652736⁻¹).and ((w485833 a₀).and (w485833 (w825663 D₀.L ℚ)⁻¹)))).exists
  have w314287 := N.factorial_pos
  generalize N.factorial = N at *
  obtain ⟨C₁, c1⟩ := w747341 (w810138.w994896.w982392 (v286093.w716345 h₀)) (of fun k l => (w093127 (ρ₀ k) * w093127 (ρ₀ l)).trace)
  obtain ⟨C₂, c2⟩ := w747341 (Q := 1) (w810138.w994896.w982392 .one) (w093127 a₀ * w093127 a₀)
  obtain ⟨w684624, w708359⟩ := w708359 n
  obtain ⟨_, _, -, w261767⟩ := w261767 D₀ y₀ t₀ w996675.cut n
  obtain ⟨w032096, w365333⟩ := w365333 (n * n)
  choose w130284 hct using fun i => w708367.ext s₀ (w996675.cut.inv i).2.2.1
  generalize hK : N + 1 + (w684624 + 1) * w032096 = K
  refine ⟨K * 20 + (w130284 0 + w130284 1 + C₁ + n * n * N ^ 2 * C₂ * m₀), q, fun D ι X t s₁ w807418 b ex => ?_⟩
  generalize hc : K * 20 + (w130284 0 + w130284 1 + C₁ + n * n * N ^ 2 * C₂ * m₀) = c
  have w857491 : ∀ {i j}, i ≤ j → (X + 2) ^ i ≤ (X + 2) ^ j := Nat.pow_le_pow_right (by omega)
  obtain ⟨w641148, -, w514042, w136914⟩ := w261767 D ι X t s₁ w807418 b ex
  obtain ⟨-, S, w763186, w826752⟩ := w708359 D X w807418 s₁ b.2.2.2.2.1
  obtain ⟨F, _, _, _, ω, -, hω⟩ := w926680.w682902.w435932 s₁ w641148
  obtain ⟨ε, G, g⟩ := w065420 s₀ b hω
  have h₁ := b.2.2.2.1 _ h₀
  obtain ⟨τ, w516402⟩ : ∃ τ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ φ x, φ x = τ φ x := ⟨fun φ => (IsTotallyReal.complexEmbedding_isReal φ.toRingHom).embedding,
    fun φ x => (ComplexEmbedding.IsReal.coe_embedding_apply _ x).symm⟩
  have hτ : ∀ x, (w205635 F x : ℝ) = ∑ φ, τ φ x := fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ← w516402, Complex.ofReal_ratCast]; exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))
  obtain ⟨w644953, w579066, w247127, w187560⟩ := hat (R := F) p
  obtain ⟨η, a2, hη⟩ := w187560 ε g.c
  obtain ⟨j, -, hj⟩ := g.v879376 b s₀ w579066
  have w367541 : w246276 F a₀ * w246276 F a₀ * η = j • η := (w542506 rfl a2).trans (w774360 hB fun u =>
    (w052607 hη w247127 u).symm.trans ((congrArg (w371417 F ρ₀ <| · *ᵥ u) hj).trans (w135551 hη j u)))
  have w133629 : η * η = η := w774360 hB fun u => (w052607 hη hη u).symm.trans ((congrArg (w371417 F ρ₀ <| · *ᵥ u) g.g.v011996).trans (hη u))
  have w368481 : ∀ k, η * w246276 F (ρ₀ k) = w371417 F ρ₀ (εᵀ k) := fun k => by rw [← w478753, ← hη, mulVec_single_one]; rfl
  have w513421 : (D₀.n : ℚ) • η.map (w205635 F) = (D.n : ℚ) • 1 := by
    rw [← mul_one (η.map _), ← hB, mul_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := fun l => congrFun₂ (g.v075571 b s₀ s₁) l k
    rw [← mul_assoc, ← w763502, w368481, w817179, ← smul_mul_assoc, ← smul_mul_assoc, smul_sum]
    simp only [Matrix.smul_apply, map_apply, smul_eq_mul, one_apply] at this
    simp [smul_smul, this]
  have := nontrivial_of_ne _ _ w996675.pair.2
  have n0 := Nat.cast_ne_zero (R := ℚ).2 (w708367.w951349 s₀).ne'
  have w512593 : η ≠ 0 := fun e => smul_ne_zero (Nat.cast_ne_zero.2 (w708367.w951349 s₁).ne') one_ne_zero (w513421.symm.trans (by simp [e]))
  have w400965 : G ≠ 0 := fun e => w512593 (w774360 hB fun u => (hη u).symm.trans (by simp [← g.i, e]))
  have w440171 : ∀ σ : F →+* ℝ, w093127 a₀ * w093127 a₀ * η.map σ = σ j • η.map σ := fun σ => by
    rw [← w175459, ← w367541, Matrix.map_mul, Matrix.map_mul, w582862]; rfl
  have w571971 := fun σ => v480196 p pos w996675.pair.2 (w440171 σ) (w460173 σ w512593)
  have φ₀ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : Nonempty (Fin D.n) := ⟨⟨0, w708367.w951349 s₁⟩⟩
  have fr : Module.finrank ℚ F ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ω.toRatAlgHom.toLinearMap) ω.injective).trans (by
    simpa [Module.finrank_matrix] using Nat.mul_le_mul w807418 w807418)
  obtain ⟨Δ, s, d0, d1, cod, s0, w233073, w582664, pr⟩ := w365333 F (ω.toRatAlgHom.toLinearMap ⁻¹' (w692049.w277309 '' S)) ((X + 2) ^ (w684624 + 1) : ℕ) (N ^ 2 * j) fr
    (by exact_mod_cast (show 2 ≤ (X + 2) ^ 1 by simp).trans (w857491 (by omega)))
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 w314287.ne')) fun e => (w571971 (τ φ₀)).ne (by rw [e, map_zero])) (fun f _ => by
      rw [← Submodule.apply_mem_span_image_iff_mem_span (f := ω.toRatAlgHom.toLinearMap) ω.injective, Set.image_preimage_eq_of_subset
        (f := ω.toRatAlgHom.toLinearMap)
        fun w m => (hω w).1 (w763186.le (Submodule.subset_span m))]
      exact w763186.ge ((hω _).2 ⟨f, rfl⟩)) fun w ⟨A, m, e⟩ => ⟨w110703 ω.injective e, fun φ => by
      obtain ⟨v, v0, k⟩ := w603000 ((w034225 (τ φ) (g.v407895 w)).trans (by rw [← Matrix.map_mul, Matrix.smul_mul, Matrix.one_mul, w175459])) (w460173 _ w400965)
      have := w826752 A m _ h₁ v
      rw [show A.map Int.cast = w093127 (ω w) from (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm).trans (congrArg w093127 e), k, w770535, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_smul] at this
      have := le_of_mul_le_mul_right this ((v286093.w716345 h₁).dotProduct_mulVec_pos v0)
      rw [w516402, Complex.norm_real]
      exact abs_le_of_sq_le_sq ((pow_two _).trans_le (this.trans (by rw [← Nat.cast_pow, ← pow_mul]; exact_mod_cast w857491 (by omega)))) (by positivity)⟩
  obtain ⟨m, P, -, lt⟩ := E.w344946.w502884 (L := ⟨0, by simp, by simp⟩) (w327887.2 fun x => by simp [ad]) w133629
  have lq : w915273 η P := ⟨lt.v062926, lt.inj, lt.w856639⟩
  have w855561 := fun A (h : Commute A (w246276 F a₀)) => show Commute A η from w542506 h (w301901 a2)
  choose ρ hρ using fun k => lq.ex (w855561 _ (w183173 p (Gᵀ k)))
  obtain ⟨a, ha⟩ := lq.ex (w855561 _ ((Commute.refl _).smul_left (s * N)))
  have V : w915289 ε G ρ₀ a₀ η P (s * N) j ρ a := ⟨lq, a2, hη, w367541, hρ, ha, mul_ne_zero s0 (Nat.cast_ne_zero.2 w314287.ne'), w512593, by
    rwa [mul_pow, mul_assoc]⟩
  choose e he using fun i => lq.ex (V.w729349 (w986238 i))
  obtain ⟨a', w141433, ha'⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  have hz := fun Z φ => w329105.1 (w757506 (w329105.2 ((w034225 (τ φ) ha').trans (congrArg (· * _) (w582862 _ _))) :) Z :)
  have hz₀ := fun φ => (hz Z₀ φ).trans (congrArg (· * P.map (τ φ)) w512847)
  have ht := fun i => g.w731930 b (ex i).1 (ex i).2 (w996675.cut.inv i).2.2.1
  have w345815 : ∀ x y, (w246276 F x, y) ∈ w287700 P → D₀.n * y.trace = D.n * x.trace := fun x y h => by
    rw [lq.v159054 h, AddMonoidHom.map_trace (w205635 F), w272220, ← smul_eq_mul, ← trace_smul, ← mul_smul_comm, w513421, mul_smul_comm, mul_one, trace_smul,
      smul_eq_mul]
  have pp := V.v908891 hτ p g he ht f₀ (w571971 (τ φ₀)) hz₀ (Algebra.adjoin_le (Set.singleton_subset_iff.2 (w189860 w141433)) (aeval_mem_adjoin_singleton _ _))
    h₀ h₁ (fun i => ⟨(w136914 i).1, (w136914 i).2.1, (ex i).2, (w136914 i).2.2.1⟩) w514042 (mul_left_cancel₀ n0 (by
      rw [w345815 _ _ (he 0), w345815 _ _ (he 1), w777707 (p.inv 0).2.2.2.1, w777707 (p.inv 1).2.2.2.1, p.cross.1]))
  have d := V.det p
  obtain ⟨r, w575353, r1, r2⟩ := b.1
  generalize hQ : N * r * Δ = Q
  have fin : ∀ i ≤ 20, ∀ A : w427199 m ℚ, (∀ u v, ((Q ^ i : ℕ) : ℚ) * A u v ∈ (⊥ : Subring ℚ)) → w921278 ((X + 2) ^ c) A := fun i l A h =>
    w708367.w773418.2 ⟨_, by rw [← hQ]; positivity, (Nat.pow_le_pow_left (show Q ≤ (X + 2) ^ K by
      rw [← hQ, ← hK, pow_add, pow_succ, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (w708367.w962675 _ _) (by omega)) (by exact_mod_cast d1)) _).trans
      ((pow_mul _ _ _).symm.trans_le (w857491 ((Nat.mul_le_mul_left _ l).trans (by omega)))), h⟩
  have iN : ∀ {b} {A : w427199 b ℚ}, (∀ u v, (A u v).den ∣ N) → w109292 Q 1 (w246276 F A) := fun h => w149618 fun u v =>
    (h u v).trans ⟨r * Δ, by rw [← hQ, pow_one, mul_assoc]⟩
  have w951392 : ∀ {b c} {A : Matrix (Fin b) (Fin c) F}, (∀ w, ∀ Z ∈ S, w692049.w277309 Z = ω w → ∀ u v, (r : ℚ) * (w • A).map (w205635 F) u v ∈ (⊥ : Subring ℚ)) →
      w109292 Q 1 A := fun {_ _ A} h u v => by
    have := cod (r * A u v) fun w ⟨Z, m, e⟩ => (Subring.mem_bot.1 (h w Z m e u v)).imp fun z e => by
      rw [e, mul_left_comm, ← Rat.cast_natCast]; exact pm _ _ _
    convert mul_mem (natCast_mem _ N) (show _ ∈ integralClosure ℤ F from this) using 1
    rw [← hQ]; push_cast; ring
  have cl : ∀ {b c} {ψ : w427199 b ℚ} (A : Matrix (Fin b) (Fin c) F), ψ.det ≠ 0 → w246276 F ψ⁻¹ * (w246276 F ψ * A) = A := fun A h => by
    rw [← Matrix.mul_assoc, ← w675402, nonsing_inv_mul _ h.isUnit, w568596, Matrix.one_mul]
  have w882648 := (iN w892391).mul (w951392 (A := w246276 F (w825663 D₀.L ℚ) * G) fun w Z _ e u v => by
    have k : w246276 F (w825663 D₀.L ℚ) = w825663 D₀.L F := Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [g.g.v757872 (k ▸ w240050.w620167.w823596.w825663 fun x => (w327887.1 g.c x).symm) (C := ω w * ι) (by
      rw [w675402, ← Matrix.mul_assoc, g.o, Matrix.smul_mul, g.i]), ← g.w825663, ← e]
    simp only [mul_apply, transpose_apply, mul_sum, sum_mul, ← mul_assoc, mul_right_comm (r : ℚ)]
    refine sum_mem fun _ _ => sum_mem fun l _ => mul_mem (mul_mem ?_ (intCast_mem _ _)) (intCast_mem _ _)
    obtain ⟨k, e⟩ := r2 l u
    rw [e, mul_comm _ k, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
    exact mul_mem (natCast_mem _ _) (intCast_mem _ _))
  rw [cl _ (w084195 D₀.mem)] at w882648
  have w155595 : w109292 Q 5 η := fun u v => by
    rw [← mul_one η, ← w568596, ← hB, w442127, mul_sum, Matrix.sum_apply, mul_sum]
    refine sum_mem fun k _ => ?_
    rw [w675402, ← mul_assoc η, w368481, ← g.i]
    exact (((w882648.mul (w149618 (i := 1) fun u v => (r2 u v).trans ⟨N * Δ, by rw [← hQ]; ring⟩)).w371417 (fun l => iN (n1 l)) k).mul (iN (w570428 k))) u v
  obtain ⟨O, hO⟩ := lt.int
  have w008724 : w109292 Q 0 (O.map (w974190 F)) := fun u v => by rw [pow_zero, one_mul]; exact (O u v).2
  have w370917 : w109292 Q 5 P := hO ▸ w155595.mul w008724
  have w807418 : ∀ i A B, (A, B) ∈ w287700 P → Commute A η → w109292 Q i A → ∀ u v, ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := fun i A B h c k =>
    (k.mul w008724).w807418 lt ((w072722.1 h).trans (by rw [hO, ← Matrix.mul_assoc, c.eq, Matrix.mul_assoc]))
  have w246440 : ∀ x : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)), a₀ * x = x * a₀ := fun x => Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
    (by rintro _ (rfl | ⟨k, rfl⟩); exacts [rfl, (p.lie k k).2.2])
  choose κ hκ using fun x => lq.ex (V.w729349 (w246440 x))
  refine ⟨m, ρ, w357546 P w652736, a, _, e, ⟨⟨s₁, h₁, b.2.2.2.2.1.trans (by exact_mod_cast (show X ≤ (X + 2) ^ 1 by simp).trans (w857491 (by omega))),
    fun i => (w136914 i).2.2.1⟩, ⟨pp, (V.v791575 p (w571971 (τ φ₀))).1, ?_⟩, fun x h k => ?_, fun i x h k => ?_, ⟨fun k => fin 3 (by omega) _
      (w807418 _ _ _ (hρ k) (w855561 _ (w183173 p _)) (w882648.w371417 (fun l => iN (n1 l)) k)), fin 11 (by omega) _
      (((show w109292 Q 5 Pᵀ from fun u v => w370917 v u).mul (iN w809400)).mul w370917).v159054, fin 2 (by omega) _ ?_, w708367.w773418.2 ⟨_, one_pos, le_rfl,
      w807418 0 _ _ ha (w855561 _ ((Commute.refl _).smul_left _)) fun u v => ?_⟩, ?_, fun i => ⟨?_, fin 1 (by omega) _
      (w807418 _ _ _ (he i) (V.w729349 (w986238 i)) (iN (w074350 i)))⟩⟩, q0, fun i v h f => ?_, fun v => ?_⟩,
    ⟨⟨⟨⟨κ, lq.w145165 (hκ 1) w073720 w568596⟩, fun x y => lq.w145165 (hκ _) (w052607 (hκ x) (hκ y)) (w675402 _ _)⟩, lq.w145165 (hκ 0) w302371 w757076,
      fun x y => lq.w145165 (hκ _) (w533347 (hκ x) (hκ y)) (map_add (w626589 F) _ _)⟩, fun r => lq.w145165 (A' := algebraMap ℚ _ r) (hκ _) (algebraMap_mem (w287700 P) r)
      ((w626589 F).commutes r)⟩, fun x => ⟨lq.w067924 (hκ x) ha ((Commute.map (w246440 x).symm (w626589 F)).smul_right _), fun ⟨k, w450000, w456038, h⟩ => fin 0 (by omega) _
      (w807418 _ _ _ (hκ x) (V.w729349 (w246440 x)) (w149618 fun u v => (h u v).trans (le_antisymm w456038 w450000).dvd)), fun k h => lq.w145165 (hκ x) (V.w608099 p g k) (congrArg _ h),
      fun i h => lq.w145165 (hκ x) (he i) (congrArg _ h), fun y h => v179057 (hκ x) (hκ y) ((w675402 _ᵀ _).symm.trans ((congrArg _ h).trans (w675402 _ _))),
      fun h => ?_⟩, ?_⟩
  · have J := fun φ => w329105.1 (w193770 (w135551 (w329105.2 (V.J (y := w039537 ι y₀) (y₀ := y₀) p (τ φ) (hz₀ φ)) :) (Real.pi / 2)) :)
    simp only [g.w421220] at J
    exact .of_dotProduct_mulVec_pos ((w995999 hτ J).symm ▸ isSelfAdjoint_sum _ fun φ _ => isHermitian_conjTranspose_mul_mul _ pos.1 :
      IsHermitian (_ * w961203 ρ _ _)) fun v n => v844016 hτ d J n fun φ => pos.dotProduct_mulVec_pos
  · obtain ⟨C, u, w, l⟩ := V.v105279 h
    obtain ⟨B, m, h⟩ := V.up (w663472 (Algebra.adjoin F {w246276 F a₀}).toSubmodule fun φ => w189860 (w996675.w051283 _ (w613096 φ w) fun i =>
      l _ _ (V.w608099 p g i) (p.lie i i).2.2 (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (k i) _) φ))
    exact lq.w145165 h u rfl ▸ m
  · obtain ⟨C, u, w, l⟩ := V.v105279 h
    exact lq.w067924 u (he i) (w663472 (LinearMap.eqLocus (.mulRight F (w246276 F (e₀ i))) (.mulLeft F (w246276 F (e₀ i)))) fun φ => Commute.map
      (w996675.w481399 i _ (w613096 φ w) fun y f => l _ _ (V.w344810 p g y) (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (p.lie i i).2.2 _)
        (k _ (by rw [mulVec_mulVec, (ex i).1, ← mulVec_mulVec, f])) φ) (w626589 F))
  · have := (iN w888237).mul (w951392 (A := w246276 F w652736 * (P * w246276 F (w357546 P w652736)⁻¹)) fun w Z m e u v => by
      obtain ⟨C, k⟩ := lq.w268028 (w • 1 : w427199 m₀ F)
      have := w109292.w807418 (Q := 1) (i := 0) lt (fun u v => by
        rw [pow_zero, one_mul, Matrix.smul_apply, one_apply]; split_ifs
        exacts [mul_mem (w110703 ω.injective e) (one_mem _), mul_mem (w110703 ω.injective e) (zero_mem _)]) k v u
      rw [← Matrix.mul_assoc, ← Matrix.smul_mul, w763502, lq.v757872 (V.w537118 p) (k.trans (by rw [mul_smul_comm, mul_one])),
        mul_nonsing_inv_cancel_right _ _ d.isUnit]
      exact mul_mem (natCast_mem _ _) (by simpa using this))
    rw [cl _ p.cm.2.1] at this
    exact this.w807418 lt (by rw [← Matrix.mul_assoc, lq.fix])
  · rw [pow_zero, one_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_mem w233073 (by simpa using w149618 (F := F) (Q := N) (i := 1) (by simpa using w539055) u v)
  · rw [lq.v159054 V.w141433, smul_mul_assoc, one_mul, trace_smul, w777707 w133629, ← Rat.cast_le (K := ℝ), Rat.cast_neg, hτ, ← sum_neg_distrib]
    refine (sum_le_card_nsmul _ _ (((X + 2) ^ (K * 2) * (N ^ 2 * C₂ * m₀) : ℕ) : ℝ) fun φ _ => ?_).trans ?_
    · obtain ⟨v, w573381⟩ := not_forall.1 (mt ext_iff_mulVec.2 (w460173 (τ φ) w512593))
      have k := c2 (η.map (τ φ) *ᵥ v)
      have l := PosDef.one.dotProduct_mulVec_pos (zero_mulVec v ▸ w573381)
      rw [star_trivial, one_mulVec] at l
      rw [mulVec_mulVec, w440171, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, one_mulVec, abs_of_pos l, abs_of_neg (w571971 _)] at k
      have w456038 := w582664 φ
      rw [w516402, Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_pow, ← pow_mul] at w456038
      have w475049 := pow_le_pow_left₀ (abs_nonneg _) (w456038.trans (Nat.cast_le.2 (w857491 (show _ ≤ K by omega)))) 2
      have w303567 : (η.rank : ℝ) ≤ m₀ := Nat.cast_le.2 η.rank_le_width
      have := (w571971 (τ φ)).le
      rw [smul_eq_mul, map_mul, map_mul, map_pow, map_mul, map_natCast, map_natCast, mul_pow, ← sq_abs (τ φ s), mul_assoc, mul_assoc, ← mul_neg,
        ← mul_neg, ← neg_mul, pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow N, mul_assoc]
      exact mul_le_mul w475049 (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_mul_le_mul_right k l) w303567 (by positivity) (by positivity)) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
    · rw [nsmul_eq_mul, Rat.cast_natCast, ← Nat.cast_mul, Nat.cast_le, card_univ, AlgHom.card, mul_left_comm]
      refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ fr).trans (w708367.w962675 _ X))).trans ((pow_add _ _ _).symm.trans_le (w857491 ?_))
      rw [← mul_assoc, ← mul_assoc]; omega
  · obtain ⟨t', u, w, l⟩ := hct i D ι X X b
    exact w708367.v584265 b w (ex i).2 (u.trans (ex i).1.symm) ▸ w708367.w278755 l (w857491 (by fin_cases i <;> simp <;> omega))
  · rw [w770535, w568010 ((w576490 h₁).1 h)]
    exact V.w749805 hτ p g he ht f₀ (fun k => by rw [g.w421220]; exact hq i) h f
  · have := V.w707494 hτ p g (b := 1) (B := 1) (w568596 (R := F) ▸ w073720) (Commute.one_right _) v
    simp only [w364151, map_one, mul_one] at this
    rw [this, (g.w770535 hτ).2, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ((congrArg _ ?_).trans_le (c1 _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((w708367.w962675 _ X).trans (w857491 (by omega)))) (w708367.w842308 h₀ _)))
    generalize G.map (τ φ) *ᵥ v = u
    rw [v647467, pow_two, sum_mul_sum]
    simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, of_apply, mul_sum, smul_eq_mul, mul_assoc, mul_comm (trace _)]
  · obtain rfl : κ x = a' := lq.w145165 (hκ x) ha' (congrArg _ h)
    exact ⟨w141433, fun Z k => w253639 hτ d fun φ => (hz₀ φ).trans (k ▸ (hz Z φ).symm)⟩
  · have := w345815 1 1 (w568596 (R := F) ▸ w073720)
    rw [trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, mul_comm, mul_comm (D.n : ℚ)] at this
    exact_mod_cast this

end w581521.w569026.w002806
