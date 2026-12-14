import P.M15173
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w524098
open Matrix Complex Filter Topology w581521.L w172291 w925456
variable {D : w063846} {n : Fin D.n → ℕ} (C : ∀ i, Fin (n i) → w427199 D.n ℤ) {R S : Type} [CommRing R] [CommRing S]

def w061356 (Θ : ∀ i, Fin (n i) → w427199 D.n R) : w427199 D.n R :=
  of fun k i => ∑ j, ∑ l, (C i j k l : R) * (ad D.L R (Pi.single l 1) * Θ i j).trace
theorem w658853 (f : R →+* S) (Θ) : f.mapMatrix (w061356 C Θ) = w061356 C fun i j => f.mapMatrix (Θ i j) := Matrix.ext fun k i => by
  simp only [w061356, RingHom.mapMatrix_apply, map_apply, of_apply, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => congrArg _ ((AddMonoidHom.map_trace f _).trans ?_)
  rw [← w818388 f, ← w600122]
  exact congrArg trace (map_mul f.mapMatrix _ _)
theorem w489307 [Algebra ℚ R] {c : ∀ i, Fin (n i) → ℚ} {N T : ℕ} (w314287 : 0 < N) (hC : ∀ i j, w277309 ℚ (C i j) = (N * c i j) • (w825663 D.L ℚ)⁻¹)
    {Θ : ∀ i, Fin (n i) → w427199 D.n R} {v : w427199 D.n R} (h : ∀ i, ∑ j, c i j • (N * T) • Θ i j = ad D.L R (v *ᵥ Pi.single i 1)) :
    T • w061356 C Θ = v := by
  have k : w246276 R (w825663 D.L ℚ)⁻¹ * w825663 D.L R = 1 := by
    rw [show w825663 D.L R = w246276 R (w825663 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm, ← map_mul,
      nonsing_inv_mul _ (w084195 D.mem).isUnit, map_one]
  rw [← one_mul v, ← k, mul_assoc]
  ext a i
  rw [mul_apply, Matrix.smul_apply, w061356, of_apply, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := w891079 (L := D.L) (Pi.single l 1) (v *ᵥ Pi.single i 1)
  rw [single_one_dotProduct, mulVec_mulVec, mulVec_single_one, ← h] at this
  rw [show (w825663 D.L R * v) l i = _ from this, Finset.mul_sum, trace_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_intCast (algebraMap ℚ R), show ((C i j a l : ℤ) : ℚ) = _ from congrFun₂ (hC i j) a l, mul_smul_comm, mul_smul_comm,
    trace_smul, trace_smul, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, map_natCast, Algebra.smul_def (c i j), nsmul_eq_mul,
    nsmul_eq_mul, show w246276 R (w825663 D.L ℚ)⁻¹ a l = algebraMap ℚ R ((w825663 D.L ℚ)⁻¹ a l) from rfl]
  push_cast; ring
theorem w270208 (f : R →+* S) (a : w295602 D.n ℤ) : f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a := funext fun _ => map_intCast f _

theorem w692707 (w924829 : F.w311857) (w236842 : w980100.w912355) (f670928 : w612598) (w720830 : w348088) (el : w159209) (fx : w719271) (w731930 : w523965) (w485162 : F.w814132) (w059456 : F.w406020) : w167885 := by
  intro D e he
  obtain ⟨V, t, s, sp⟩ := w236842 D 3 three_pos dvd_rfl
  obtain ⟨π, h, w510753⟩ := v424999 w924829 f670928 w720830 he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (w510753 (Pi.single i 1)))
  choose γ w674276 w780643 using fun i j => (g i j).2
  obtain ⟨⟨b, w277002⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : (Σ i, Fin (n i)) × Fin D.n × Fin D.n => c p.1.1 p.1.2 * (w825663 D.L ℚ)⁻¹ p.2.1 p.2.2
  choose z hz using hb
  have w314287 : 0 < b.natAbs * b.natAbs := mul_self_pos.2 (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero w277002))
  obtain ⟨C, hC⟩ : ∃ C : ∀ i, Fin (n i) → w427199 D.n ℤ, ∀ i j, w277309 ℚ (C i j) = ((b.natAbs * b.natAbs : ℕ) * c i j) • (w825663 D.L ℚ)⁻¹ :=
    ⟨fun i j => of fun k l => b * z (⟨i, j⟩, k, l), fun i j => Matrix.ext fun k l => by
      have : ((z (⟨i, j⟩, k, l) : ℤ) : ℚ) = b • (c i j * (w825663 D.L ℚ)⁻¹ k l) := hz _
      show ((b * z _ : ℤ) : ℚ) = _ * _
      rw [Int.cast_mul, this, ← Int.cast_natCast, Int.natAbs_mul_self, zsmul_eq_mul]; push_cast; ring⟩
  generalize b.natAbs * b.natAbs = N₀ at w314287 hC
  refine ⟨N₀, w314287, fun M ν M0 w654583 T H => ?_⟩
  have w744651 := mul_pos w314287 M0
  have w561525 : 3 ∣ N₀ * M := dvd_mul_of_dvd_right w654583 _
  have gi : ∀ {A B : w427199 D.n ℤ}, w277309 ℚ A = w277309 ℚ B → A = B := fun k => Matrix.map_injective Int.cast_injective k
  choose! B _ hB using fun N w314287 w447294 γ m => (T.int N w314287 w447294 γ m).1
  have w971503 : ∀ N N', 0 < N' → 3 ∣ N → N ∣ N' → ∀ γ ∈ D.w499190 3, ∀ β : w473129 D.n, ν N (w430843 γ) = w430843 β → w217210 N (B N' γ).1 β.1 :=
    fun N N' a a3 d γ m β k => by
      obtain ⟨δ, d1, d2⟩ := (T.mem N _ ((el D).2.2.1 γ m)).2 N' a a3 d
      rw [hB N' a (a3.trans d) γ m, k] at d2
      rw [w545402, gi (d2.trans (map_mul (w277309 ℚ) _ _).symm), map_mul, w751940 d1, one_mul]
  have w643057 : ∀ N, 0 < N → ∀ γ ∈ D.w499190 3, ∃ t : w427199 D.n ℤ, (B (N₀ * M * N) γ).1 - γ.1 = (N₀ * M) • t := fun N a γ m => by
    obtain ⟨β, w747348, w583709⟩ := H γ m
    have := w545402.1 (w971503 _ _ (mul_pos w744651 a) w561525 (dvd_mul_right _ N) γ m _ w583709)
    rw [Units.val_mul, map_mul, w751940 w747348, one_mul, ← w545402] at this
    choose t ht using this
    exact ⟨of t, Matrix.ext fun i j => (ht i j).trans (nsmul_eq_mul _ _).symm⟩
  choose! τ hτ using w643057
  obtain ⟨u, hu⟩ : ∃ u : ℕ → w427199 D.n ℤ, ∀ N, u N = 1 + M • w061356 C fun i j => τ N (γ i j) := ⟨_, fun _ => rfl⟩
  have co : ∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N') := fun N N' a d => by
    have a' := Nat.pos_of_dvd_of_pos d a
    rw [w545402, hu, hu, map_add, map_add, map_nsmul, map_nsmul, w658853, w658853]
    congr 3
    funext i j
    refine (w545402.1 fun k l => ?_).symm
    have := w971503 _ _ (mul_pos w744651 a) (w561525.mul_right N) (mul_dvd_mul_left _ d) _ (w674276 i j) _
      (hB _ (mul_pos w744651 a') (w561525.mul_right N) _ (w674276 i j)) k l
    rw [← sub_sub_sub_cancel_right _ _ (γ i j).1, hτ N a' _ (w674276 i j), hτ N' a _ (w674276 i j), ← smul_sub, Matrix.smul_apply,
      nsmul_eq_mul, Nat.cast_mul _ N] at this
    exact Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 w744651.ne') this
  have w085608 : ∀ N, 0 < N → ∀ᶠ m : ℕ in atTop, N ∣ m.factorial := fun N a => (eventually_ge_atTop N).mono fun m => Nat.dvd_factorial a
  obtain ⟨w, w247127, w187560, w850106⟩ := w391106 f670928 w720830 el fx w731930 w485162 w059456 h t s w510753 T (fun m => N₀ * M * m.factorial)
    (fun m => ⟨mul_pos w744651 m.factorial_pos, w561525.mul_right _⟩) fun N a => (w085608 N a).mono fun m d => d.mul_left _
  have w392929 : ∀ γ ∈ D.w499190 3, w399938.mapMatrix (w527848 fun m => (B (N₀ * M * m.factorial) γ).1) * w = w * w277309 v204123 γ.1 := fun γ m =>
    (w850106 _ ((el D).2.2.1 γ m) (w662402.mapMatrix (w527848 _)) fun k => (hB _ (mul_pos w744651 k.factorial_pos) (w561525.mul_right _) γ m).symm).trans
      (congrArg _ (w877267 (algebraMap ℚ v204123) _))
  have sq : ∀ {A A' : w427199 D.n (ℕ → ℤ)}, (∀ m, (Pi.evalRingHom _ m).mapMatrix A = (Pi.evalRingHom _ m).mapMatrix A') → A = A' :=
    fun k => Matrix.ext fun i j => funext fun m => congrFun₂ (k m) i j
  obtain rfl : w399938.mapMatrix (w527848 fun m => u m.factorial) = w := by
    rw [show (w527848 fun m => u m.factorial) = 1 + M • w061356 C fun i j => w527848 fun m => τ m.factorial (γ i j) from sq fun m => by
      rw [map_add, map_one, map_nsmul, w658853]; exact hu _, map_add, map_one, map_nsmul, w658853,
      w489307 C w314287 hC (v := w - 1) fun i => ?_, add_sub_cancel]
    have e1 := congrArg (w246276 v204123) (hg i)
    rw [w355513, ← w101144, w818388, map_sum] at e1
    have e2 : (w - 1) * w246276 v204123 π = w - 1 := by
      rw [mul_sub, mul_one, sub_eq_sub_iff_sub_eq_sub] at w187560
      rw [sub_mul, one_mul, w187560]
    rw [← e2, ← mulVec_mulVec, sub_mulVec, one_mulVec, w550753]
    refine (w412582 w247127).mul_right_cancel ?_
    rw [sub_mul, ← w247127.2]
    erw [← e1]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_nsmul, show (N₀ * M) • (w527848 fun m => τ m.factorial (γ i j)) = (w527848 fun m => (B (N₀ * M * m.factorial) (γ i j)).1) -
      w277309 _ (γ i j).1 from sq fun m => by rw [map_nsmul, map_sub, w877267]; exact (hτ _ m.factorial_pos _ (w674276 i j)).symm,
      map_sub, w877267, map_smul, ← w780643, map_sub, map_one, show w246276 v204123 (w430843 (γ i j)) = _ from w877267 (algebraMap ℚ v204123) _, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, w392929 _ (w674276 i j), mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  refine ⟨u, fun i j => by rw [hu, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _, co, fun N a => ?_⟩
  have f1 : ∀ᶠ m in atTop, (w744206 N m).mapMatrix (w527848 fun m => u m.factorial) = w277309 (ZMod N) (u N) :=
    (w085608 N a).mono fun m d => (w545402.1 (co N _ m.factorial_pos d)).symm
  refine ⟨fun x => ⟨?_, fun k i => ?_⟩, ⟨(u N).det • (u N).adjugate, ?_⟩, fun γ m β w447294 k => ?_⟩
  · have := w247127.2 (w399938 ∘ Int.castRingHom _ ∘ x)
    rw [w101144, ← w600122 w399938, ← w600122 w399938, ← map_mul, ← map_mul] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (w630743 this a)).exists
    rw [map_mul, map_mul, w600122, w600122, ← w101144, a1, w270208] at a2
    rw [w545402, map_mul, map_mul, w600122, w600122, ← w101144, a2]
  · have e1 : w246276 v204123 π *ᵥ (w399938 ∘ Int.castRingHom _ ∘ x) = 0 := by
      rw [w270208, ← w270208 (algebraMap ℚ v204123)]
      exact (w101144 _ _ _).trans ((congrArg (algebraMap ℚ v204123 ∘ ·) (h.z _ k)).trans (funext fun _ => map_zero _))
    have := congrArg (· *ᵥ (w399938 ∘ Int.castRingHom _ ∘ x)) w187560
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, e1, sub_zero, w101144] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (w271445 (congrFun this i) a)).exists
    have a3 := congrFun (w101144 (w744206 N m) (w527848 fun m => u m.factorial) (Int.castRingHom _ ∘ x)) i
    rw [a1, w270208, w101144] at a3
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ((a3.trans a2).trans (map_intCast _ _)).symm
  · have := congrArg det (w954675.w825663 w247127.2 (mul_nonsing_inv _ w247127.1))
    rw [det_mul, det_mul, det_transpose, mul_right_comm, ← w399938.map_det, ← map_mul,
      show w825663 D.L v204123 = (algebraMap ℚ v204123).mapMatrix (w825663 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ v204123) _).symm,
      ← RingHom.map_det] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (w271445 (y := 1) ((((w084195 D.mem).isUnit.map (algebraMap ℚ v204123)).mul_right_cancel
      (this.trans (one_mul _).symm)).trans (map_one w399938).symm) a)).exists
    rw [map_mul, map_one, RingHom.map_det, a1, ← RingHom.map_det, ← map_mul] at a2
    rw [w545402, smul_mul_assoc, adjugate_mul, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod N),
      show (((u N).det * (u N).det : ℤ) : ZMod N) = 1 from a2, one_smul]
  · have := w392929 γ m
    rw [← w877267 w399938, ← map_mul, ← map_mul] at this
    obtain ⟨l, ⟨a0, a1⟩, a2⟩ := (((w085608 N a).and f1).and (w630743 this a)).exists
    rw [map_mul, map_mul, a1, w877267] at a2
    rw [w545402, map_mul, map_mul, ← a2, ← w545402.1 (w971503 N _ (mul_pos w744651 l.factorial_pos) w447294 (a0.mul_left _) γ m β k)]
    rfl

end w581521.w240050.w524098
