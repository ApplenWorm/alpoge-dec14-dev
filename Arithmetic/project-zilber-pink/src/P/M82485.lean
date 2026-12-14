import P.M66812

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.C.w767639
open Matrix MvPolynomial w581521 w581521.w704916 w581521.w704916.P w399838.K w399838.w060607
open w397618 (w534253 w340002)
open M (w594299 v132643 w758404)
variable {F : ℕ → ℕ} {T : w534253} {ξ x : T.X}
theorem w273828 {f c c'} (v : Val ⊥ ξ f c') {g h : T.R} (e : T.φ f * T.ι g = T.ι h) (n : T.ev x g ≠ 0) (k : c * T.ev x g = T.ev x h) :
    Val ⊥ x f c := by
  obtain ⟨j, A, -, B, -, a, b, w858269, e1, -⟩ := v
  have fx : ∀ f, f ∈ T.v062926 ⊥ := fun f γ q => by rw [Subgroup.mem_bot.1 q, map_one]; rfl
  have e2 : ∀ d, T.φ f * T.ι ((T.w868153 g).coeff d) = T.ι ((T.w868153 h).coeff d) := fun d => by
    have := congrArg (fun r => T.ι ((T.w868153 r).coeff (d + j))) (show g * A = h * B from w644635 (by rw [map_mul, map_mul, ← e, ← e1]; ring))
    simp only [map_mul, w534253.w929262 a, w534253.w929262 b, Polynomial.coeff_mul_monomial, ← e1] at this
    exact mul_right_cancel₀ ((map_ne_zero_iff _ w644635).2 fun z => w858269 (by rw [z, map_zero])) (Eq.trans (by ring) this)
  obtain ⟨d, -, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((Polynomial.eval₂_eq_sum_range _ _).symm.trans
    ((w534253.w075451 g x 1).trans (by rw [one_smul]))).trans_ne n)
  refine ⟨d, _, fx _, _, fx _, w534253.w279595 h d, w534253.w279595 g d, left_ne_zero_of_mul q, e2 d, mul_right_cancel₀ n ?_⟩
  rw [mul_right_comm, k, ← map_mul, ← map_mul]
  exact congrArg _ (w644635 (by rw [map_mul, map_mul, ← e, ← e2]; ring))
variable (g : w265480 F) (r1 : w758404 F)
include g r1

theorem w446381 (va : w026662) (w726233 : M.w951829 F) : w176375 (w733626 F) := by
  intro T m R m0 ξ ε gp n a i f w465623 h
  obtain rfl := a.hn
  obtain ⟨e, he, hε⟩ := w194487 gp
  have : w219439 (w601798 g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : w219439 (w601798 g m0.1) T.k 0 := ⟨m0.2.2.2.2.1⟩
  have t : ∀ b, w816339 ℂ ((w601798 g m0.1).v836415 10) (w594299 m ξ) (e (T.φ (a.t b))) := fun b => by
    rw [(a.ht b).1, map_div₀, he, he]; exact w361102 (s := w601798 g m0.1) r1 (w979956 _) (w979956 _)
  have v0 : T.w907786 a.t ≠ 0 := right_ne_zero_of_mul ((m.jac a.I a.t fun b => (a.ht b).1).symm.trans_ne
    ((map_ne_zero_iff _ w644635).2 fun z => w465623 (by rw [z, mul_zero, map_zero])))
  have v1 : T.w907786 (Function.update a.t i f) = T.w907786 a.t * T.φ (a.d i f) ^ T.k := by
    have : (of fun p b => T.d p (Function.update a.t i f b)) = (of fun p b => T.d p (a.t b)) * updateCol 1 i fun j => a.d j f :=
      Matrix.ext fun p b => ((((va T).2.2 m _).2 a).1 _ _).trans (Finset.sum_congr rfl fun j _ => congrArg _ (Eq.trans (by
        rw [Function.update_apply]; split_ifs; exacts [rfl, (a.ht b).2 j]) updateCol_apply.symm))
    simp only [w534253.w907786, this, det_mul, ← cramer_apply, cramer_one, Module.End.one_apply, mul_pow, map_mul, map_pow, mul_assoc]
  have := w726233 T m _ (w249396 m0 ((w601798 g m0.1).up (i := 0) (j := 10))) ξ e a.t (Function.update a.t i f) gp.1 he (w230881 fun b => w572892 (t b) (by
    rw [Function.update_apply]; split_ifs; exacts [hε f ▸ w504751 h ((w601798 g m0.1).up (i := 0)), t b]))
  rw [v1, mul_div_cancel_left₀ _ v0, map_pow, hε] at this
  exact w504751 (w993930 (s := w601798 g m0.1) (k := 11) r1 T.kpos (w504751 this ((w601798 g m0.1).v639272 10).ge)) ((w601798 g m0.1).up (j := 99))

theorem w413317 (en : M.w530540 F) (w341874 : M.w447751 F) : w721651 (w733626 F) := by
  intro T m R m0 ξ ε gp ι _ f c h
  classical
  obtain ⟨e, he, hε⟩ := w194487 gp
  replace h : ∀ i, w816339 ℂ R (w594299 m ξ) (ε (f i)) := fun i _ => h (i, ())
  choose P p1 p2 u w042049 using fun i => lead (m := m) he (ω := T.φ (f i)) (hε (f i) ▸ h i)
  have : w219439 (w601798 g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : w219439 (w601798 g m0.1) (Fintype.card ι) 0 := ⟨c⟩
  have e1 : ∀ i, ε (f i) * T.ev ξ (aeval m.z (P i)) = T.ev ξ (u i) := fun i => by rw [← hε, ← he, ← he, ← map_mul, w042049]
  have t : ∀ i, w816339 ℂ ((w601798 g m0.1).v836415 9) (w594299 m ξ) (T.ev ξ (aeval m.z (P i))) := fun i => w504751 (w621070 m0.1 m0.2.1
    (P := map (algebraMap w340002 ℂ) (P i)) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p1 i).1, fun α => by
      rw [coeff_map]; exact K.P.w174985 _ ((p1 i).2 α)⟩ (w907492 (w511838 (Int.ofNat_le.2 (K.P.v224196 m0.1 (k := 1))) (K.P.v224196 m0.1))) (by simp)
        (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)) (w349825 g (n := 9) (by omega) R)
  have G := w341874 T m _ (w249396 m0 ((w601798 g m0.1).up (i := 0) (j := 11))) (ι ⊕ ι) (Sum.elim (fun i => aeval m.z (P i)) u) (o097893 _ _ _) fun i =>
    w657114 ((en T m _ (w249396 m0 ((w601798 g m0.1).up (i := 0) (j := 10))) _).1 ξ gp.1 (by
      cases i with
      | inl i => exact w504751 (t i) (w601798 g m0.1).up
      | inr i => rw [Sum.elim_inr, ← e1]; exact w489208 (s := w601798 g m0.1) r1 (w504751 (h i) ((w601798 g m0.1).up (i := 0))) (t i))) ((w601798 g m0.1).v639272 10).ge
  obtain ⟨S, G, hS⟩ : ∃ S : (m.κ → ℂ) × (ι ⊕ ι → ℂ) → Prop, w671894 (F ((w601798 g m0.1).v836415 11)) S ∧ ∀ w, S w ↔ ∃ x, (w594299 m x, fun i =>
    T.ev x (Sum.elim (fun i => aeval m.z (P i)) u i)) = w := ⟨_, G, fun _ => Iff.rfl⟩
  refine ⟨fun v => ∃ w : (m.κ → ℂ) × (ι ⊕ ι → ℂ), S w ∧ ∀ i, w.2 (.inl i) ≠ 0 ∧ v i * w.2 (.inl i) = w.2 (.inr i), ?_,
    ⟨_, (hS _).2 ⟨ξ, rfl⟩, fun i => ⟨(map_ne_zero_iff _ gp.1).2 (p2 i), e1 i⟩⟩, fun v ⟨w, q, k⟩ => ?_⟩
  · have := v783589.w303121.w601798 g m0.1
    have := (w673381.v376620 (s := w601798 g m0.1) (K.P.w377051 G ((w601798 g m0.1).v639272 11).ge)).comp
    exact w946645 (w601798 g m0.1) 99
  · obtain ⟨x, rfl⟩ := (hS _).1 q
    exact ⟨x, fun i => w273828 (gp.2 _) (w042049 i) (k i).1 (k i).2⟩

theorem w927159 (va : w026662) (en : M.w530540 F) (w293067 : w176375 F) : w861704 (w733626 F) := by
  intro T m R m0 ξ ε gp D o K μ ψ n a a' c c' γ π w265582 h hp w648733 w465623 _
  obtain ⟨e, he, hε⟩ := w194487 gp
  obtain ⟨π₀, p, -⟩ := (va T).2.1 γ
  have w855738 : ∀ f, ψ (π₀ f) = π (ψ f) := fun f => let ⟨_, q, k⟩ := w265582.pull γ π₀ p; (k f).trans (w032700 q hp _)
  choose r hr using fun i => w212521 va p (a.t i)
  obtain ⟨s, sF, w980156, a2, w092168⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.v836415 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ s.v836415 99 = w733626 F R :=
    ⟨w601798 g m0.1, rfl, fun _ => (w601798 g m0.1).up (i := 0), w349825 g (n := 1) (by omega), rfl⟩
  subst sF
  have : w219439 s (Fintype.card m.κ) 0 := ⟨m0.2.1.trans (w980156 0)⟩
  have : w219439 s n 0 := ⟨a.hn.trans_le (m0.2.2.2.1.trans (w980156 0))⟩
  have w513829 : ∀ b i, ψ (a.d i (π₀ (a'.t b))) = c.δ i ((pull c' (w653165 γ) hp).t b) := fun b i => by rw [((h i).2.2 _).1, w855738, (h b).2.1]; rfl
  have hY : ∀ i j, ψ (π₀ (a'.d j (r i))) = (pull c' (w653165 γ) hp).δ j (c.t i) := fun i j => by
    rw [w855738, ((h j).2.2 _).2, ← w774783, ← w855738, hr, (h i).1]; rfl
  have d : ∀ k i f, w816339 ℂ (s.v836415 k) (w594299 m ξ) (ε f) → w816339 ℂ (s.v836415 (k + 1)) (w594299 m ξ) (ε (a.d i f)) := fun k i f q =>
    s.v639272 k ▸ w293067 T m _ (w249396 m0 (w980156 k)) ξ ε gp n a i f w465623 q
  have w737277 : ∀ b i, w816339 ℂ (s.v836415 12) (w594299 m ξ) (ε (a.d i (π₀ (a'.t b)))) := fun b i => d 11 i _ (by
    have z := fun j => w504751 (((en T m _ (w249396 m0 (w980156 9)) _).2 (w657114 (w648733 j) (w980156 9))).1 ξ) (s.v639272 9).ge
    rw [← hε, p, (a'.ht b).1, map_div₀, w584038, w584038, map_div₀, he, he]
    exact w361102 r1 (z _) (z _))
  have w393421 : ∀ i j, w816339 ℂ (s.v836415 14) (w594299 m ξ) (ε (π₀ (a'.d j (r i)))) := fun i j => w208701 r1 a2 (J := of fun b i => ε (a.d i (π₀ (a'.t b))))
    (Y := of fun i j => ε (π₀ (a'.d j (r i)))) w737277 (Matrix.ext fun b j => by
      have : ∑ i, a.d i (π₀ (a'.t b)) * π₀ (a'.d j (r i)) = if b = j then 1 else 0 := ψ.injective (by
        simp only [map_sum, map_mul, w513829, hY, mul_comm (c.δ _ _), ← w303268 c, w704916.v405338.dt, apply_ite ψ, map_one, map_zero, eq_comm])
      simpa only [map_sum, map_mul, apply_ite ε, map_one, map_zero, mul_apply, of_apply, one_apply] using congrArg ε this) i j
  have w510753 : ∀ (a : w688233 m n) x, a.w231743 x → ∀ b, ψ (a.t b) ∈ μ.O (o.pr x) ∧ ∀ f, ψ f ∈ μ.O (o.pr x) → ψ (a.d b f) ∈ μ.O (o.pr x) := fun a x q b =>
    let ⟨_, k, v⟩ := w265582.co n a; ⟨(k b).1 ▸ ((v x q).2 b).1, fun f u => (k b).2 f ▸ ((v x q).2 b).2 _ u⟩
  have pm : ∀ x, a.w231743 x → ∀ f, ψ (π₀ f) ∈ μ.O (o.pr x) ↔ ψ f ∈ μ.O (o.pr (γ • x)) := fun x q f => by
    rw [w855738, o.eqv]; exact ((hp _).2 _ ((w265582.co n a).choose_spec.2 x q).1).1
  have w448801 : ∀ x, a.w231743 x → a'.w231743 (γ • x) → ∀ i j, ψ (π₀ (a'.d j (r i))) ∈ μ.O (o.pr x) := fun x q q' i j =>
    (pm x q _).2 ((w510753 a' _ q' j).2 _ ((pm x q _).1 ((hr i).symm ▸ (w510753 a x q i).1)))
  choose κ w456038 w475049 using fun u : w689164 n => w417255 c _ ψ (a.d · ·) (fun i f => ((h i).2.2 f).1) (J := of _) (Y := of _) w513829 hY
    (fun k f => w816339 ℂ (s.v836415 (2 * k + 14)) (w594299 m ξ) (ε f) ∧ ∀ x, a.w231743 x → a'.w231743 (γ • x) → ψ f ∈ μ.O (o.pr x))
    (fun k => by rw [map_zero, map_zero]; exact ⟨w292513 (w399838.K.P.v224196 (s.w774495 _)), fun _ _ _ => zero_mem _⟩)
    (fun b i => ⟨w504751 (w737277 b i) s.up, fun x q q' => (w510753 a x q i).2 _ ((pm x q _).2 (w510753 a' _ q' b).1)⟩) (fun k f ⟨v, w⟩ => ⟨⟨w504751 v s.up, w⟩, fun j => by
      simp only [map_sum, map_mul]
      exact ⟨⟨w658492 r1 (fun i => w504751 (w393421 i j) s.up) fun i => d _ i f v, fun x q q' => sum_mem fun i _ => mul_mem (w448801 x q q' i j)
        ((w510753 a x q i).2 f (w x q q'))⟩, fun i => ⟨w489208 r1 (w504751 (w393421 i j) s.up) (w504751 v s.up), fun x q q' =>
          mul_mem (w448801 x q q' i j) (w x q q')⟩⟩⟩) 3 u.1 u.2
  exact ⟨κ, w230881 fun u => w230881 fun v => w504751 (w456038 u v).1 (s.up.trans_eq w092168), fun x q q' u v => ⟨_, (w265582.val x _ _).2 ⟨(w456038 u v).2 x q q', rfl⟩⟩,
    fun u => (w831363 c' _ hp _ _).symm.trans (w475049 u)⟩

end w399838.C.w767639
