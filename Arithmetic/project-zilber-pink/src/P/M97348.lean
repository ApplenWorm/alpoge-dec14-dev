import P.M52592
import P.M15518
import P.M88707
import P.M06093

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w252491
open Matrix Finset Complex w581521.L w581521.LT w581521.w209888.R w896752 w765703 w581521.E.w344946
open w926680 (w871141)
open w209888 (v657442 w525304 w101737 w220970)
variable {D : w063846} {U : w508236 D.n} {t : w295602 D.n ℤ} {a : w295602 D.n ℚ}
theorem w140811 (h : a ∈ D.w481399 U) : ∀ b ∈ v657442 D U, ad D.L ℚ a *ᵥ b = 0 :=
  (w225901 (V := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 fun ω m b u => by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← w327887.1 m, ← mulVec_mulVec, w605519, w860166.1 h b u, neg_zero, mulVec_zero]
theorem w388446 {n : ℕ} {x : w295602 n ℂ} (h : x ∈ v015092 ⊥) : x = 0 := (w121806 (S := ⊥)).2 (fun a m => by rw [m]; exact map_zero _) h
theorem w997855 {n N : ℕ} {A : w427199 n ℤ} {α : w427199 n ℚ} (h : w692049.w277309 A = (N : ℚ) • α) : w789840 N (w871141 α) := fun i j => by
  rw [show ((N : ℂ) • w871141 α) i j = (A i j : ℂ) by simpa [w871141, w692049.w277309] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ h i j).symm]
  exact isIntegral_intCast _

set_option maxHeartbeats 800000 in
theorem w015397 (ty : w101737) (el : w220970) (pl : w210422) : w288868 := by
  intro D
  have w924829 := w442372 w764984 w926741 w172982 w337615
  have w485162 := w782889 w764984 w926741 w924829 (w819838 w764984 w926741 w172982)
  obtain ⟨c₀, el⟩ := el D
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, ∑ j, (w825663 D.L ℤ i j).natAbs := ⟨_, rfl⟩
  refine ⟨(K + 2 + 1 + 1) * c₀ + 1, fun y U t B E q e x 𝔱 δ R F gp fa tr w022064 => ?_⟩
  have w410407 := gp.w336717.1.1
  have s := w569572 w485162 w410407
  have h := w887058.1 fa
  obtain ⟨⟨t1, t2⟩, w823203, w748634⟩ := gp.w524655
  have tt : w684624 t ∈ w525304 D U t := ⟨t1, w567354 _⟩
  have tV : ∀ a ∈ w525304 D U t, ∀ b ∈ v657442 D U ⊔ w525304 D U t, ad D.L ℚ a *ᵥ b = 0 := fun a m =>
    sup_le (c := LinearMap.ker (ad D.L ℚ a).mulVecLin) (w140811 m.1) fun b k => w748634 a m b k.2
  have w899990 : ∀ a ∈ v657442 D U ⊔ w525304 D U t, ∀ b ∈ v657442 D U ⊔ w525304 D U t, ad D.L ℚ a *ᵥ b ∈ v657442 D U := fun a m b k => by
    obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 m
    rw [w512220, add_mulVec, tV a' a2 b k, add_zero]
    obtain ⟨b, w747348, b', w583709, rfl⟩ := Submodule.mem_sup.1 k
    rw [mulVec_add, w605519 a b', w140811 w583709.1 a a1, neg_zero, add_zero]
    exact (w345817 w410407.1).2.1 a a1 b w747348
  have w591963 : w525304 D U t ≤ 𝔱 := fun a m => tr.tor.2.1 ▸ w860166.2 fun b k => by rw [w605519, tV a m b (tr.sub.2 k), neg_zero]
  have w947202 : ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0 := t2 _ t1 (w567354 _)
  have w150603 := fun e fa => (ty D U y gp.w336717.1).2 e (v657442 D U ⊔ w525304 D U t) x 𝔱 fa ⟨w410407.1.1, fun a m b k => Submodule.mem_sup_left (w899990 a m b k), by
    obtain ⟨a, a1, a2⟩ := (w924829 D U y w410407.1).2.2.1
    rw [w384980, ← add_sub_cancel a y]
    refine Submodule.add_mem_sup (w156905.2 w510716 a1) (w442435.ge ⟨a2, w990276.2 fun φ => ?_⟩)
    rw [LinearMap.mem_ker, mulVecLin_apply, w605519, ← w194913, w550753, sub_mulVec, w947202, w796401.1 (w663332 t1) a a1, sub_zero,
      neg_eq_zero]
    exact funext fun _ => map_zero φ⟩ (fun a m b k => w899990 a m b (Submodule.mem_sup_left k))
    ⟨tr.sub.1.1, w156905.2 le_sup_left tr.sub.1.2⟩ tr.tor.1 tr.tor.2.1 tr.sub.2
  obtain ⟨w773159, ε, σ, μ, ν, w873955, w636152, w564829, w432345, hμ, sl, w450665, w948310, w986990, w293545, kind⟩ := w150603 e fa
  have w269297 : ∀ a ∈ v015092 𝔱, ∀ b ∈ v015092 (v657442 D U), w059037 D.L a b ∈ v015092 (v657442 D U) :=
    w190160 fun a m b k => w899990 a (tr.sub.2 m) b (Submodule.mem_sup_left k)
  have w366591 : ∀ a ∈ v015092 (w525304 D U t), ∀ b ∈ v015092 (v657442 D U), w059037 D.L a b = 0 := fun a m b k =>
    w388446 (w190160 (V := w525304 D U t) (W' := ⊥) (fun a m => w140811 m.1) a m b k)
  have w376380 : ∀ P : Submodule ℂ (w427199 D.n ℂ), (∀ ω ∈ W.w137743 D, w871141 ω ∈ P) → ε ∈ P := fun P k =>
    Submodule.span_le.2 (by rintro _ ⟨ω, m, rfl⟩; exact k ω m) w564829
  have w077609 : ε ∈ w481399 D.L ℂ := fun a => w376380 (LinearMap.eqLocus (LinearMap.mulRight ℂ _) (LinearMap.mulLeft ℂ _)) fun ω m =>
    (w121806 (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (w871141 ω) ∘ₗ w447472 D.L ℂ) (LinearMap.mulRight ℂ (w871141 ω) ∘ₗ w447472 D.L ℂ))).2
      (fun b _ => by
        change w871141 ω * ad D.L ℂ (w512442 _ b) = ad D.L ℂ (w512442 _ b) * w871141 ω
        rw [w953561]; exact (w709852 _ _).symm.trans ((congrArg w871141 (m b)).trans (w709852 _ _))) (w101330.2 fun _ => trivial)
  have w326978 : ∀ a b, w059037 D.L a (ε *ᵥ b) = ε *ᵥ w059037 D.L a b := fun a b => by rw [w059037, w059037, mulVec_mulVec, mulVec_mulVec, w077609]
  have w317754 : ∀ V : w508236 D.n, (∀ ω ∈ W.w137743 D, ∀ a ∈ V, ω *ᵥ a ∈ V) → ∀ a ∈ v015092 V, ε *ᵥ a ∈ v015092 V := fun V k a m =>
    w376380 ((v015092 V).comap ((mulVecBilin ℂ ℂ).flip a)) fun ω o => w210872 (fun b u => w342161 ω b ▸ w451526 (k ω o b u)) a m
  have w175661 : ∀ a ∈ v015092 𝔱, ε *ᵥ a ∈ v015092 𝔱 := fun a m => w510844 R fun b k => by rw [w326978, w059037, (R.w648953 b k).1 a m, mulVec_zero]
  have w877260 := w317754 _ fun ω o => w910639 (U := U) (w327887.2 o)
  have w337609 := v252668 R h.id fun a m => h.v473848 s (w269297 a m)
  obtain ⟨i, hi⟩ : ∃ i, e *ᵥ R.z i = R.z i := by_contra fun d => by
    have k : ∀ b, e *ᵥ b ∈ v015092 𝔱 := fun b => by
      rw [← sub_add_cancel b (∑ j, R.π j *ᵥ b), mulVec_add, mulVec_sum]
      refine add_mem (w510844 R fun a m => by rw [← h.v473848 s (w269297 a m), w059037, (R.w648953 a m).1 _ (R.dec b).1, mulVec_zero])
        (sum_mem fun j _ => ?_)
      obtain ⟨r, k⟩ := w044465 R j b
      rw [← k, mulVec_smul, (w337609 j).resolve_left fun k => d ⟨j, k⟩, smul_zero]
      exact zero_mem _
    obtain ⟨a, a1, a0⟩ := h.ex
    exact a0 (h.w382957 s a1 fun b m => (R.w648953 _ (m ▸ k b)).1 _ (a1 ▸ k a))
  have w160708 : ∀ τ : ℂ ≃+* ℂ, e *ᵥ τ ∘ R.z i = τ ∘ R.z i → e.map τ = e := fun τ k => by_contra fun d => (R.w314679 i).1 (by
    rw [← hi, w768982, mulVec_mulVec, h.w775305 s (h.map τ fun τ _ => w400170 τ) (Ne.symm d), zero_mulVec, ← w768982, hi] at k
    exact funext fun j => (map_eq_zero τ).1 (congrFun k j).symm)
  have w727161 : μ ∈ v015092 𝔱 := hμ ▸ w175661 _ (w400170 σ (Submodule.smul_mem _ _ (w318149 tr.tor.1.2.2)))
  have w139820 : ε *ᵥ μ = μ := by rw [hμ, mulVec_mulVec, w873955]
  refine ⟨⟨fun a m => w382937 fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (h.v473848 s (w269297 a m) _).symm,
    fun i j hi d d' => ?_, le_trans (by omega) w773159⟩, fun a b => have := w022064.pt.2.2.1; w777801.w130735 fun τ w412269 => congrFun₂ (w160708 τ (by
      rwa [show τ ∘ R.z i = R.z i from funext fun j => w412269 _ ((w022064.pr i).2.2.2.1 j)])) a b, w160708 starRingAut ?_, ε, μ, ?_⟩
  · by_cases m : w059037 D.L (R.z i) (R.z j) ∈ v015092 𝔱
    · refine by_contra fun z => d' (R.inj _ _ fun a k => ?_)
      have := (R.w648953 a k).1 _ m
      rw [w059037, v511422, ((R.w648953 a k).2 i).1, ((R.w648953 a k).2 j).1, w758509, smul_mulVec, mulVec_smul, ← add_smul, smul_eq_zero] at this
      rw [((R.w648953 a k).2 i).2, eq_neg_iff_add_eq_zero, add_comm]
      exact this.resolve_right fun o => z (by rw [o, mulVec_zero])
    · exact sl _ _ _ (by rw [← hi, mulVec_mulVec, w636152]) (fun a k => ⟨⟨_, Module.End.mem_eigenspace_iff.2 ((R.w648953 a k).2 i).1⟩, _,
        Module.End.mem_eigenspace_iff.2 ((R.w648953 a k).2 j).1⟩) (w905124 R i) rfl m
  · obtain ⟨r, k⟩ := w044465 R (R.w571971 i) (starRingAut ∘ R.z i)
    rw [← (w022064.pr i).2.2.2.2.1, show (R.π i).map star *ᵥ _ = _ from (w768982 starRingAut _ _).symm, (R.w314679 i).2.1] at k
    rw [← k, mulVec_smul, (w337609 _).resolve_right fun o => (R.w314679 i).1 ?_]
    have := h.v089970 s (w269297 _ (R.co i).1) hi
    rw [show e *ᵥ ad D.L ℂ _ *ᵥ _ = _ from h.v473848 s (s.sub _ (hi ▸ h.le _)) _, o, w059037, w059037, w059037, mulVec_zero, w611040, zero_mulVec,
      ((R.w648953 _ (R.co i).1).2 i).1, v150566] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  suffices ∃ (w : GL (Fin D.n) ℂ) (q' : ℕ), q' ≤ _ ∧ μ - e *ᵥ μ ∈ v015092 (w525304 D U t) ∧ w ∈ G D.L ℂ ∧ (∀ b, e *ᵥ b = b → w.1 *ᵥ b = b) ∧
      (∀ a ∈ v015092 𝔱, w.1 *ᵥ a = a) ∧ 0 < q' ∧ w789840 q' w.1 ∧ w789840 q' w⁻¹.1 ∧ (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧
      (∀ k ∈ G D.L ℂ, k ∈ v888293 {e} → (∀ a ∈ v015092 (w525304 D U t), k ∈ v817048 a) → w.1 * k.1 = k.1 * w.1) ∧
      ∀ v, w.1 *ᵥ v = v → ε *ᵥ v = v → ∀ b, e *ᵥ b = b → e *ᵥ w059037 D.L v b = w059037 D.L v b by
    obtain ⟨w, q', a1, a2, a3, w560602, w531508, w142267, a7, w955566, w595379, w506672, w970436⟩ := this
    refine ⟨w, q', a1, ⟨w873955, w636152, w077609, fun ω m => ?_⟩, ⟨w727161, w139820, w615239 ?_, fun z => ?_, a2, w591963⟩, a3,
      w382937 fun j => (mulVec_mulVec _ _ _).symm.trans (w560602 _ (h.w221971 _)), fun a m => ⟨w531508 a m, ?_⟩, w142267, a7, w955566, w595379, fun k g =>
        ⟨fun p p' => w183834.2 fun _ m => m ▸ w506672 k g p p', fun a a0 w986238 p => w183834.2 fun _ m => m ▸ w382937 fun j => s.ext fun b => ?_⟩⟩
    · exact (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε))).2 (by
        rintro _ ⟨ω, m, rfl⟩; exact Submodule.mem_span_singleton.2 ((w432345 ω m).imp fun _ => Eq.symm)) (w475653 m))).imp fun _ => Eq.symm
    · have : ad D.L ℂ (σ ∘ (-I • v337716 x)) = σ.mapMatrix (-I • ad D.L ℂ (v337716 x)) := by
        rw [← w758509]; exact ext fun i j => by simp [ad, Matrix.sum_apply]
      rw [hμ, w329292 w077609, Commute.mul_pow (w077609 _), this, ← map_pow, smul_pow, w178239 (w915505 tr.tor.1.1), pow_three ε, w873955, w873955,
        neg_pow, I_pow_three]
      norm_num
    · obtain ⟨v, ⟨⟨v, rfl⟩, v2⟩, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt Submodule.finrank_eq_zero.2 ((Nat.zero_le _).trans_lt w293545).ne')
      have := (h.v089970 s (w269297 μ w727161) (h.w221971 v)).symm.trans (Module.End.mem_eigenspace_iff.1 v2)
      rw [z, w059037, w611040, zero_mulVec, one_smul] at this
      exact v0 this.symm
    · change w⁻¹.1 *ᵥ a = a
      nth_rw 1 [← w531508 a m]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have w374330 : ∀ k ∈ G D.L ℂ, k ∈ v888293 {w.1} ⊓ v817048 a → ∀ b, e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b := fun k g p =>
      v959090 h s g a0 w986238 p.2.1 fun x => w970436 _ (by rw [mulVec_mulVec, w183834.1 p.1 _ rfl, ← mulVec_mulVec, w560602 _ (h.w221971 _)]) (by
        rw [mulVec_mulVec, w183834.1 g.2 _ w077609, ← mulVec_mulVec, mulVec_mulVec x, w636152])
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← w374330 k g p, h.w537118, h.w537118, v939934 g, v939934 g, h.w537118, w374330 _ (inv_mem g) (inv_mem p)]
  rcases kind with ⟨⟨μ, rfl⟩, ev⟩ | ⟨ev, w597132⟩
  · obtain ⟨c', w033081⟩ := w658816 R w450665 w986990
    obtain ⟨g, hg⟩ := tor pl w022064 dvd_rfl w022064.pt.2.1 w450665 w033081
    obtain ⟨co, f1, ⟨w, g1, e1, w791086⟩, ⟨⟨k, hk⟩, -⟩, -⟩ := hg (-1) (by norm_num)
    rw [inv_neg_one, ← e1] at w791086
    rw [← e1] at co f1 hk
    have ww : ∀ a, w.1 *ᵥ w.1 *ᵥ a = a := fun a => by
      nth_rw 1 [← w791086]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have w452275 : ∀ b, w.1 *ᵥ b = b ↔ ∃ u v, u + v = b ∧ e *ᵥ u = u ∧ ∀ a, w059037 D.L (e *ᵥ a) v = 0 := fun b => by
      refine Iff.trans ?_ ((SetLike.ext_iff.1 ev b).trans (Submodule.mem_sup.trans ⟨fun ⟨_, ⟨u, rfl⟩, v, m, k⟩ =>
        ⟨_, v, k, h.w221971 u, fun a => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m _) ⟨a, rfl⟩⟩, fun ⟨u, v, k, p, m⟩ =>
        ⟨u, ⟨u, p⟩, v, (Submodule.mem_iInf _).2 fun _ => (Submodule.mem_iInf _).2 fun ⟨a, o⟩ => o ▸ m a, k⟩⟩))
      refine ⟨fun p => ?_, fun m => iSup_le (a := LinearMap.eqLocus w.1.mulVecLin LinearMap.id) (fun i v m => (co (2 * i) v
        (w719129.2 (by push_cast; exact Module.End.mem_eigenspace_iff.1 m))).trans (by
          rw [(even_two_mul i).neg_one_zpow]; exact one_smul _ _)) m⟩
      rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℂ), two_smul]
      nth_rw 2 [← p]
      refine (Submodule.mem_comap (f := LinearMap.id + w.1.mulVecLin) (x := b)).1 (w986990.ge.trans (iSup_le fun i v m => ?_) (Submodule.mem_top (x := b)))
      rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply, mulVecLin_apply, co i v m]
      rcases i.even_or_odd' with ⟨j, rfl | rfl⟩
      · exact Submodule.mem_iSup_of_mem j (by push_cast at m; exact add_mem m (Submodule.smul_mem _ _ m))
      · rw [(odd_two_mul_add_one j).neg_one_zpow, neg_one_smul, add_neg_cancel]; exact zero_mem _
    have w063158 : ∀ f : w295602 D.n ℂ →+ w295602 D.n ℂ, Function.Surjective f → (∀ a, f (e *ᵥ a) = e *ᵥ f a) →
        (∀ a b, f (w059037 D.L a b) = w059037 D.L (f a) (f b)) → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ f b = f b := fun f o p r b m => by
      obtain ⟨u, v, rfl, k, k'⟩ := (w452275 b).1 m
      exact (w452275 _).2 ⟨_, _, (map_add f u v).symm, by rw [← p, k], o.forall.2 fun a => by rw [← p, ← r, k', map_zero]⟩
    have w537118 : ∀ a b, v027078 D.L (w.1 *ᵥ a) b = v027078 D.L a (w.1 *ᵥ b) := fun a b => w791086 ▸ v939934 g1 a b
    have w334453 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ σ ∘ b = σ ∘ b := fun σ m =>
      w063158 (σ.toAddMonoidHom.compLeft _) (w560509 σ fun a => ⟨a, rfl⟩) (fun a => (w768982 σ e a).trans (by rw [m]; rfl)) fun a b =>
        (w768982 σ _ b).trans (congrArg (· *ᵥ _) (ext fun i j => by simp [ad, Matrix.sum_apply]))
    have w794211 : ∀ k ∈ G D.L ℂ, k ∈ v888293 {e} → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ k.1 *ᵥ b = k.1 *ᵥ b := fun k g p =>
      w063158 k.1.mulVecLin.toAddMonoidHom (fun a => ⟨k⁻¹.1 *ᵥ a, (mulVec_mulVec a k.1 k⁻¹.1).trans (by rw [k.mul_inv, one_mulVec])⟩)
        (fun a => (mulVec_mulVec a k.1 e).trans (by rw [← w183834.1 p e rfl, ← mulVec_mulVec]; rfl)) (w954675.w059037 (show w954675 D.L k.1 from g.1.1))
    have w174216 : w789840 q w.1 := fun a b => by
      rw [hk, smul_add, smul_sum, Matrix.add_apply, Matrix.sum_apply]
      refine IsIntegral.add (by
        rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [isIntegral_natCast, isIntegral_zero]) (IsIntegral.sum _ fun j _ => ?_)
      rw [smul_comm]
      refine (IsIntegral.sub ?_ isIntegral_one).mul ((w022064.pr j).2.1 a b)
      rcases (k j).even_or_odd with o | o <;> rw [o.neg_one_zpow]
      exacts [isIntegral_one, isIntegral_one.neg]
    refine ⟨w, q, (by omega : q ≤ B + q + 2).trans (Nat.le_self_pow (by omega) _), (sub_eq_zero.2 (h.w221971 μ).symm).symm ▸ zero_mem _,
      g1, fun b m => (w452275 b).2 ⟨b, 0, add_zero b, m, fun _ => mulVec_zero _⟩, f1, w022064.pt.2.1, w174216, w791086.symm ▸ w174216, fun σ m =>
        w382937 fun j => w560509 σ (P := fun a => w.1.map σ *ᵥ a = w.1 *ᵥ a) (fun a => (w768982 σ _ a).symm.trans (w128007 s ww w537118
          (f := σ.toAddMonoidHom.compLeft _) (f' := (σ.symm ∘ ·)) (fun a b k => ?_) (w334453 σ m) (w334453 σ.symm ?_) a).symm) _,
      fun k g p _ => w382937 fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact w128007 s ww w537118 (f := k.1.mulVecLin.toAddMonoidHom) (fun a b => (v939934 g a b).trans) (w794211 k g p)
          (w794211 _ (inv_mem g) (inv_mem p)) _, fun v m _ b k => ?_⟩
    · have := w949143 (L := D.L) σ a (σ.symm ∘ b)
      rwa [k, map_zero, show σ ∘ σ.symm ∘ b = b from funext fun _ => σ.apply_symm_apply _] at this
    · exact ext fun a b => σ.symm_apply_eq.2 (congrFun₂ m a b).symm
    · obtain ⟨u, v, rfl, p, p'⟩ := (w452275 v).1 m
      rw [w059037, w512220, add_mulVec, w605519 v, show ad D.L ℂ b *ᵥ v = 0 from k ▸ p' b, neg_zero, add_zero]
      exact h.w001567 u (p ▸ h.le u) b k
  have one : ∀ a ∈ v015092 (v657442 D U), e *ᵥ ε *ᵥ a = ε *ᵥ a := fun a m => by
    obtain ⟨T, -, T1, w074002⟩ := s.v989340
    refine (sum_eq_single e (fun e' m' d => by_contra fun z => ?_) fun d => (d ((T1 e).2 h)).elim).symm.trans (w074002 _ (w877260 a m))
    have h' := (T1 e').1 m'
    obtain ⟨r, r1, r2⟩ := h'.w481399 s (w327887.2 w077609) w877260
    have w080042 : ε * e' = e' := by
      have := congrArg (· * ε) r2
      simp only [mul_assoc, w873955, smul_mul_assoc] at this
      rw [r1, ← smul_left_injective ℂ (fun o => z (by rw [mulVec_mulVec, o, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
    have k := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range e.mulVecLin ⊓ v015092 𝔱) (LinearMap.range e'.mulVecLin ⊓ v015092 𝔱)
    have le : ∀ e, ε * e = e → LinearMap.range (mulVecLin e) ⊓ v015092 𝔱 ≤ (v015092 𝔱).map ε.mulVecLin := fun e p _ ⟨⟨v, o⟩, m⟩ =>
      ⟨_, m, o ▸ (mulVec_mulVec v ε e).trans (by rw [p]; rfl)⟩
    rw [(Submodule.eq_bot_iff (LinearMap.range e.mulVecLin ⊓ v015092 𝔱 ⊓ (LinearMap.range e'.mulVecLin ⊓ v015092 𝔱))).2
      fun _ ⟨⟨⟨v, o⟩, _⟩, ⟨v', o'⟩, _⟩ => by
      rw [← o', mulVecLin_apply, ← h'.w221971, show e' *ᵥ v' = e *ᵥ v from o'.trans o.symm, mulVec_mulVec, h'.w775305 s h d, zero_mulVec],
      finrank_bot] at k
    have := Submodule.finrank_mono (sup_le (le e w636152) (le e' w080042))
    have := (w150603 e' (w887058.2 h')).1
    omega
  have w012955 : ∀ a ∈ v015092 𝔱, ε *ᵥ a = a → (∀ b, e *ᵥ b = b → w059037 D.L a b = 0) → a ∈ v015092 (w525304 D U t) := fun a m p k => by
    obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 ((w121806 (S := v015092 (v657442 D U) ⊔ v015092 (w525304 D U t))).2 (fun a m => by
      obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (tr.sub.2 m)
      exact map_add (w512442 _) u v ▸ Submodule.add_mem_sup (w451526 u1) (w451526 v1)) m)
    have v2 := w317754 (w525304 D U t) (fun ω o a m => ⟨w860166.2 fun b k => by
      rw [mulVec_mulVec, ← o, ← mulVec_mulVec, w860166.1 m.1 b k, mulVec_zero], (mulVec_mulVec a (ad D.L ℚ (w684624 t)) ω).trans (by
      rw [← o, ← mulVec_mulVec, show ad D.L ℚ (w684624 t) *ᵥ a = 0 from m.2, mulVec_zero])⟩) v v1
    rw [← p, mulVec_add] at k ⊢
    rwa [h.w382957 s (one u u1) fun b o => by
      have := k b o
      rw [w059037, w512220, add_mulVec, show _ *ᵥ b = 0 from w366591 _ v2 b (o ▸ h.le b), add_zero] at this
      rw [w059037, w605519, this, neg_zero], zero_add]
  obtain ⟨α, N, hN, hm, ⟨w314287, d0, A, A', hA, hA'⟩, w934057, w379032⟩ := (el y w410407.1.1 t (K * B ^ 2) w947202).2 (by
    simp only [dotProduct, mulVec, mul_sum, hK, Nat.cast_mul, Nat.cast_sum, sum_mul, Nat.cast_pow, Int.natCast_natAbs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [mul_left_comm, abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (w823203 i) (w823203 j) (abs_nonneg _) (by positivity)) (abs_nonneg _))
  have w136914 : w871141 α * w871141 α⁻¹ = 1 := by rw [← w709852, mul_nonsing_inv _ d0.isUnit, w395442]
  have hh : w954675 D.L (w871141 α) := fun a => (w121806 (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (w871141 α) ∘ₗ w447472 D.L ℂ)
    (LinearMap.mulRight ℂ (w871141 α) ∘ₗ w447472 D.L ℂ ∘ₗ (w871141 α).mulVecLin))).2 (fun b _ => by
      change w871141 α * ad D.L ℂ (w512442 _ b) = ad D.L ℂ (w871141 α *ᵥ w512442 _ b) * w871141 α
      rw [w342161, w953561, w953561]; exact (w709852 _ _).symm.trans ((congrArg w871141 (hm.1 b)).trans (w709852 _ _))) (w101330.2 fun _ => trivial)
  have cα : ∀ k, k * ad D.L ℂ (w512442 _ (w684624 t)) = ad D.L ℂ (w512442 _ (w684624 t)) * k → k * w871141 α = w871141 α * k := fun k p =>
    Algebra.adjoin_le (S := (Subalgebra.centralizer ℚ {k}).comap (Algebra.ofId ℚ ℂ).mapMatrix) (by
      rintro _ rfl _ rfl; rwa [w953561] at p) w934057 k rfl
  have m1 : w871141 (α - 1) = w871141 α - 1 := w395442 ▸ Matrix.map_sub _ Rat.cast_sub _ _
  have f1 : ∀ b, w059037 D.L (w512442 _ (w684624 t)) b = 0 → w871141 α *ᵥ b = b := fun b p => by
    have := w613361 (B := α - 1) (fun b o => by rw [sub_mulVec, (w379032 b).2 o, one_mulVec, sub_self]) 
      ((congrArg (· *ᵥ b) (w953561 (w684624 t))).symm.trans p)
    rwa [m1, sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine ⟨⟨_, _, w136914, mul_eq_one_comm.1 w136914⟩, N, hN.trans ((w314652.v049081 (w314652.w379915 (a := K + 2) (b := 1) (by omega) (pow_add (B + q + 2) K 2 ▸
    Nat.mul_le_mul (w314652.w133489 (by omega) K) (Nat.pow_le_pow_left (by omega) 2)) (by rw [pow_one]; omega)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))), w012955 _ (sub_mem w727161 (w510844 R fun a m => by
        rw [← h.v473848 s (w269297 a m), w059037, (R.w648953 a m).1 μ w727161, mulVec_zero])) (by rw [mulVec_sub, w139820, mulVec_mulVec, w636152]) fun b p => by
      rw [w059037, w550753, sub_mulVec]; exact sub_eq_zero.2 (h.v089970 s (w269297 μ w727161) p), ⟨⟨hh, hh.v308409 w136914⟩, w183834.2 fun k p => cα k (p _)⟩,
    fun b p => f1 b (w366591 _ (w451526 tt) b (p ▸ h.le b)), fun a m => f1 a ((R.w648953 _ (w451526 (w591963 tt))).1 a m), w314287, w997855 hA, w997855 hA',
    fun σ _ => w420481 σ α, fun k g _ p => (cα _ (by
      have : k.1 *ᵥ _ = _ := (p _ (w451526 tt)).1
      rw [show w954675 D.L k.1 from g.1.1, this])).symm, fun v p p' b k => ?_⟩
  have w228913 := w012955 ν w450665 w948310 fun b o => by
    obtain ⟨v, m, r⟩ := ev.ge (Submodule.mem_sup_left ⟨b, o⟩)
    rw [← show ε *ᵥ v = b from r, w326978, show w059037 D.L ν v = _ from Module.End.mem_eigenspace_iff.1 m, zero_smul, mulVec_zero]
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨a, m, rfl⟩, r⟩ := Submodule.mem_sup.1 (ev.le ⟨v, Module.End.mem_eigenspace_iff.2
    ((w267521 (S := ⊥) (fun a m => (congrArg (· *ᵥ v) (w953561 a)).trans (w613361 (A := α - 1) (fun b o => w748634 a m b ((w379032 b).1 (by
      rwa [sub_mulVec, one_mulVec, sub_eq_zero] at o))) (by rw [m1, sub_mulVec, one_mulVec]; exact sub_eq_zero.2 p))) ν w228913).trans
        (zero_smul _ _).symm), p'⟩)
  exact h.w831843 s (fun z o => by rw [← r, w059037, w512220, add_mulVec]; exact add_mem (s.sub _ (h.le u) z o) (w269297 _ (w175661 a m) z o)) k

end w581521.w608183.w252491
