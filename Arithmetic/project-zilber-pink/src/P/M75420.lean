import P.M69824

set_option autoImplicit false
noncomputable section
namespace w399838.C.w872037
open Matrix Finset Filter Topology w581521 w581521.w704916 w581521.w704916.P
open w240050 (w151962)
open w933418 (v083616)
open w397618 (w340002 w534253 w057085 Is)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {T : w534253} {o : w057085 T D} {C : D.v410370} {m : T.w558391} {ψ : T.F →+* μ.M}
  (hm : Is o 1 C 3 m) (w265582 : w758121 μ o m ψ)
local notation "w243174" => algebraMap ℂ (w018474.M μ)
include hm w265582

theorem w628036 (cn : w964983.w731612) {u : T.R} (w145921 : u ∈ T.v062926 m.Γ) {j : ℕ} (du : T.v593690 j u) {U : μ.M} (hu : w925012 μ (w320023 o u) U) {f : T.F}
    (fx : ∀ g ∈ m.Γ, ∀ π, μ.w209100 (o.mat g) π → π (ψ f) = ψ f) (h : U * ψ f ∈ w463224 μ) :
    ∃ Φ ∈ T.v062926 m.Γ, T.v593690 j Φ ∧ T.φ f * T.ι u = T.ι Φ := by
  obtain ⟨G, hG, w570789⟩ := h
  have w357546 : D.w387038 3 (T.k * j) G := ⟨hG, fun γ k y hy => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 (w701186.w508714 k)
    have w656176 : g ∈ m.Γ := (hm.w499190 g).2 ⟨γ, k, by rw [Matrix.one_mul, Matrix.mul_one]; exact hg⟩
    obtain ⟨π₀, p₀, -⟩ := (w633122 T).2.1 g
    obtain ⟨π, p, -⟩ := w265582.pull g π₀ p₀
    obtain ⟨J, hj⟩ := w925012.ex μ (w964983.P.w006277 cn (v083616 (o.mat g)))
    have pl : ∀ {f a}, w925012 μ f a → w925012 μ (fun y => f (w343542 (o.mat g) *ᵥ y)) (π a) := fun h y hy =>
      have y' := (w394796 o g).2.2.2 y hy
      have mm := ((p _).2 y hy).1.2 (h _ y').1
      ⟨mm, (((p _).2 y hy).2 mm).trans (h _ y').2⟩
    have e : π U = U * J ^ (T.k * j) := (pl hu).eq (hu.mul (hj.pow _)) fun y hy =>
      (w513848 g du hy).symm.trans (by rw [w145921 g⁻¹ (inv_mem w656176)])
    have v := (pl w570789 y hy).2
    rw [map_mul, e, fx g w656176 π p, mul_right_comm, (w570789.mul (hj.pow _) y hy).2] at v
    have a1 : v089970 γ y = w343542 (o.mat g) *ᵥ y := by rw [hg]; exact (w701186.w149260 γ y).symm
    have a2 : γ.1.map (Int.cast : ℤ → ℂ) = v083616 (o.mat g) := by rw [hg]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [a1, a2]
    exact v.symm.trans (mul_comm _ _)⟩
  obtain ⟨l, c, g, hg, e⟩ := (o.w357546 3 j G three_pos).1 w357546
  obtain ⟨j', A, B, dA, w187344, q⟩ := (T.w101846 _).1 ⟨f, rfl⟩
  by_cases w858269 : B = 0
  · exact ⟨0, fun _ _ => map_zero _, w146489 j, by rw [q, w858269, map_zero, div_zero, zero_mul]⟩
  have w277002 : T.ι B ≠ 0 := (map_ne_zero_iff _ w644635).2 w858269
  have q' : T.φ f * T.ι B = T.ι A := by rw [q]; exact div_mul_cancel₀ _ w277002
  obtain ⟨A', hA⟩ := w925012.ex μ (w933127 o (j := j') dA)
  obtain ⟨B', hB⟩ := w925012.ex μ (w933127 o (j := j') w187344)
  have fr := w348245 w265582 (j := j') dA w187344 q' hA hB
  obtain ⟨r, hr⟩ := v467982 T.ev T.ind (u * A) (fun i => g i * B) c fun x => by
    have hy := w771039 o x
    obtain ⟨s, hs⟩ := w712819 o x
    have v := (w570789.mul hB _ hy).2
    rw [mul_assoc, fr, (hu.w318516 hA _ hy).2, hs (w606058 du (j' := j') dA)] at v
    refine mul_left_cancel₀ (pow_ne_zero (j + j') s.ne_zero) (v.trans ?_)
    show G (o.pr x) * w320023 o B (o.pr x) = _
    rw [e _ hy, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← hs (w606058 (hg i).1 (j' := j') w187344), w049218, mul_assoc]
    rfl
  refine ⟨∑ i, r i • g i, fun γ k => ?_, fun s x => ?_, mul_right_cancel₀ w277002 ?_⟩
  · obtain ⟨β, b, e⟩ := w265582.w499190 γ k
    simp only [map_sum, map_smul, fun i => (hg i).2 γ β b e]
  · have := fun i => (hg i).1 s x
    simp only at this ⊢
    simp only [map_sum, map_smul, this, mul_sum, mul_smul_comm]
  · rw [mul_right_comm, q', ← map_mul, ← map_mul, mul_comm A, ← hr, sum_mul]
    simp only [smul_mul_assoc]

theorem w581994 (w457948 : v783488.v824674) (w391106 : w367078) {n : ℕ} (a : w688233 m n) (c : w704916.v405338 μ n) {x : T.X} (w273546 : a.w231743 x) (hc : ∀ b, ψ (a.t b) = c.t b) :
    ∃ U ∈ w463224 μ, w925012 μ (w320023 o (m.z (a.I 0) * m.J a.I)) U ∧ ∀ w b k, w.length ≤ 3 → w353565 (w463224 μ) U (6 * n + 8) (c.row w b k) := by
  obtain rfl : n = K.N := a.hn.trans (o.can.2.trans (w736679.w078281 K).symm)
  obtain ⟨t, -, ht⟩ := w391106 T D o C m hm K a.hn
  choose Z w512847 using fun i : Fin (K.N + 1) => w925012.ex μ (w933127 o (m.w617143 (a.I (i.cast (congrArg (· + 1) a.hn)))))
  have w903079 := v169275.P.w689833 (m := m) a.I
  obtain ⟨J, w513829⟩ := w925012.ex μ (w933127 o w903079)
  have w622489 : ∀ i, Z i ∈ w463224 μ := fun i => ⟨_, w933127 o (m.w617143 _), w512847 i⟩
  have w874362 : J ∈ w463224 μ := ⟨_, w933127 o w903079, w513829⟩
  have e : J = w243174 t * w850611 Z ^ T.k := w513829.eq ((w925012.const t).mul ((w925012.v778588 w512847).pow _)) (ht a.I)
  have z0 : m.z (a.I 0) ≠ 0 := fun z => w273546 (by rw [z, zero_mul, map_zero])
  have w846178 : ∀ b : Fin K.N, Z b.succ = c.t b * Z 0 := fun b => hc b ▸ (w348245 w265582 (m.w617143 (a.I (b.cast a.hn).succ)) (m.w617143 (a.I 0))
    (by rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ w644635).2 z0)]) (w512847 b.succ) (w512847 0)).symm
  have w204465 := mul_mem (w622489 0) w874362
  have t1 : ∀ b, w353565 (w463224 μ) (Z 0 * J) 1 (c.t b) := fun b => by
    rw [w353565, pow_one, mul_comm, ← mul_assoc, ← w846178]; exact mul_mem (w622489 _) w874362
  have t2 := fun x b => (t1 b).w107538 (μ.ξ x) w204465 (w691823 w457948 x)
  have w579066 := (isUnit_det_of_left_inverse (w359703 c)).ne_zero
  have d1 : w353565 (w463224 μ) (Z 0 * J) 1 (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero T.kpos.ne'
    have w : w850611 Z * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ = Z 0 ^ (K.N + 1) := by
      rw [w850611, w307282 (fun p => μ.ξ (K.Bᵀ p)) Z _ w846178, mul_inv_cancel_right₀ w579066]
    rw [hk, pow_succ] at e
    rw [w353565, pow_one, e, ← mul_assoc (w243174 t), ← mul_assoc (Z 0), mul_assoc _ (w850611 Z), w]
    exact mul_mem (mul_mem (w622489 0) (mul_mem (w300208 t) (pow_mem (w699435 w457948 w622489) k))) (pow_mem (w622489 0) _)
  have w269440 : ∀ b p, w353565 (w463224 μ) (Z 0 * J) (1 + K.N * (1 + 1)) (c.δ b (μ.v p)) := fun b p => by
    have := congrFun₂ (inv_eq_left_inv (w359703 c)) b p
    rw [Matrix.inv_def, Ring.inverse_eq_inv'] at this
    exact (this.subst (motive := w353565 (w463224 μ) (Z 0 * J) (1 + K.N * (1 + 1)))
      (d1.mul (w353565.v179057 w204465 (A := of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) (fun p j => t2 _ j) b p)) :)
  have w641249 : ∀ (w : List (Fin K.N)) b k, w353565 (w463224 μ) (Z 0 * J) (2 + w.length * (2 * K.N + 2)) (c.row w b k) := fun w b k => by
    induction w with
    | nil => exact (t2 _ b).mono w204465 (by simp)
    | cons i w ih =>
      show w353565 _ _ _ (c.δ i (c.row w b k))
      rw [c.sp]
      exact w353565.v078602 fun p _ => ((w269440 i p).mul (ih.w107538 (μ.ξ _) w204465 (w691823 w457948 _))).mono w204465 (by rw [List.length_cons]; ring_nf; omega)
  exact ⟨_, w204465, w925012.w318516 (F := m.z (a.I 0)) (w512847 0) w513829, fun w b k l => (w641249 w b k).mono w204465
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ l) 2).trans (by omega))⟩
omit hm w265582

theorem w044709 (cn : w964983.w731612) (w457948 : v783488.v824674) (ge : w581521.w704916.w802107) (ta : w589770) (w391106 : w367078) (w492569 : w849801) (F : ℕ → ℕ) (w779923 : w265480 F) : w190270 F := by
  have w067924 : w170348 fun {T D} o m R s E₀ _ μ ψ a c => ∃ (S : Subfield μ.M) (U : μ.M) (n : ℕ) (L : Subring T.F) (P : w544874 L s.N s.m)
      (𝓔 : Matrix (Fin s.N) (Fin D.n) μ.M), U ∈ w463224 μ ∧ (n * R ≤ F R ∧ n + n ≤ F R) ∧ Real c P (ψ.comp L.subtype) 𝓔 ∧
      (∀ f, ψ.comp L.subtype f ∈ S) ∧ (∀ i j, (𝓔 * (w825663 D.L μ.M)⁻¹ * 𝓔ᵀ) i j ∈ S) ∧ (∀ i j, (w825663 D.L μ.M)⁻¹ i j ∈ w463224 μ) ∧
      (∀ w b k, w.length ≤ 3 → w353565 (w463224 μ) U n (c.row w b k)) ∧
      (∀ l (H : w692049.w555103 s.N l) ν 𝒬, w681938 s H ν 𝒬 → ∃ τ, w257410 τ (ψ.comp L.subtype) 𝓔 𝒬 E₀) ∧
      ∀ z ∈ S, ∀ e ≤ F R, w353565 (w463224 μ) U e z → ∃ f, ψ f = z ∧ w878349 (F R) m a (fun _ => True) f := by
    intro T D o C m hm R s E₀ K μ ψ a c w942729 w296653 w265582 ⟨x, w273546⟩ hc w510753
    obtain ⟨L, ε, h1, -⟩ := (w633122 T).1 m.Γ x
    have hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (h1 _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, v⟩ => ((h1 _ _).1 v).fst⟩
    obtain ⟨P, 𝓔, ok, -, re⟩ := ge T D o m K μ ψ _ a c x L w265582 hc w510753 w273546 hL s E₀ w296653
    obtain ⟨U, w204465, hU, w723876⟩ := w581994 hm w265582 w457948 w391106 a c w273546 fun b => (hc b).1
    have w236842 := w375114 w942729.2.1.1.1 (a.hn.trans_le w942729.2.1.1.2.2.2.1)
    have hφ : ∀ f, ψ.comp L.subtype f ∈ Subfield.closure (Set.range (ψ.comp L.subtype)) := fun f => Subfield.subset_closure ⟨f, rfl⟩
    refine ⟨_, U, _, L, P, 𝓔, w204465, ⟨w236842.1.trans (w779923.le R), w236842.2.trans (w779923.le R)⟩, re, hφ, fun i j => ?_, fun i j => ?_, w723876,
      fun l H ν 𝒬 sh => ta D s l H ν 𝒬 E₀ sh w296653 T o m K μ ψ a c x L P 𝓔 w265582 w510753 w273546 hL ok re, fun z hz e le p => ?_⟩
    · rw [← inv_eq_left_inv (w492569 D K μ _ c _ L P _ 𝓔 re).1]
      exact inv_mem' _ (fun i j => hφ (P.c i * P.c j).trace) i j
    · obtain ⟨z, hz⟩ := inv_mem' (algebraMap ℂ μ.M).fieldRange (A := w825663 D.L μ.M) (fun i j => intCast_mem _ (D.L.c i * D.L.c j).trace) i j
      rw [← hz]; exact w300208 z
    obtain ⟨f, rfl⟩ : z ∈ ψ.fieldRange := Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f.1, rfl⟩) hz
    have d := w606058 (v169275.P.w689833 (m := m) a.I) (m.w617143 (a.I 0))
    rw [mul_comm (m.J _)] at d
    obtain ⟨Φ, f1, f2, w207706⟩ := w628036 hm w265582 cn (u := (m.z (a.I 0) * m.J a.I) ^ e)
      (fun γ k => by rw [map_pow, map_mul, w053239 _ γ k, m.w353905 _ γ k]) (w524589 d e) (hU.w252397 e)
      (fun g k π q => (Subfield.closure_le (t := RingHom.eqLocusField (π : μ.M →+* μ.M) (.id _))).2 (by
        rintro _ ⟨f, rfl⟩
        obtain ⟨_, v⟩ := (hL _).1 f.2
        exact w186416 w265582 w633122 k q v) hz) p
    exact ⟨f, rfl, e, le, Φ, f1, trivial, f2, by rw [← map_pow]; exact w207706⟩
  refine ⟨fun T D o C m hm R s E₀ K μ ψ a c w942729 w296653 w265582 w273546 hc w510753 w b w' b' l l' => ?_,
    fun T D o C m hm R s E₀ K μ ψ a c w942729 w296653 w265582 w273546 hc w510753 l H ν 𝒬 sh w b hw Q hQ e => ?_⟩ <;>
  obtain ⟨S, U, n, L, P, 𝓔, w204465, w236842, re, hφ, hG, hκ, w723876, hτ, fin⟩ := w067924 T D o C m hm R s E₀ K μ ψ a c w942729 w296653 w265582 w273546 hc w510753
  · refine fin _ ?_ _ w236842.2 (w353565.v489398 (fun k => w723876 w b k l) hκ fun k => w723876 w' b' k l')
    have := (w353565.v489398 (S := S.toSubring) (u := 1) (x := ψ.comp L.subtype ∘ P.w324956 w b) (y := ψ.comp L.subtype ∘ P.w324956 w' b')
      (fun i => .v376620 (hφ (P.w324956 w b i))) hG fun i => .v376620 (hφ (P.w324956 w' b' i))).v651521
    rwa [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec _ 𝓔, w474364 re, w474364 re,
      Subfield.mem_toSubring] at this
  obtain ⟨τ, hτ⟩ := hτ l H ν 𝒬 sh.tow681938
  have hR : (of fun i => c.row (w i) (b i)) = (of fun i => ψ.comp L.subtype ∘ P.w324956 (w i) (b i)) * 𝓔 :=
    Matrix.ext fun i => congrFun (w474364 re _ _).symm
  refine (fin _ ?_ _ (by simpa using w236842.1) (w353565.w582664 w204465 (Int.castRingHom μ.M) (fun z => intCast_mem _ z)
    (w353565.v817012 (B := (of fun i => c.row (w i) (b i))ᵀ) (w353565.v817012 (A := E₀.map (algebraMap ℂ μ.M)) (fun i j => .v376620 (w300208 (E₀ i j))) fun i j => .v376620 (hκ i j))
      fun k i => w723876 (w i) (b i) k ((hw i).trans (by norm_num))) Q (sh.sz.2.2.2.2 Q hQ).1 e)).imp fun _ h => h.symm
  have := (w353565.w582664 (S := S.toSubring) (one_mem _) (ψ.comp L.subtype) hφ (w353565.v817012 (B := (of fun i => ψ.comp L.subtype ∘ P.w324956 (w i) (b i))ᵀ)
    (fun i j => .v376620 (hG i j)) fun k i => .v376620 (hφ (P.w324956 (w i) (b i) k))) (τ Q) le_rfl e).v651521
  show (w582664 _ _ Q).coeff e ∈ S
  rw [Matrix.mul_assoc (E₀.map _), w759329 (Int.castRingHom μ.M), ← hτ Q hQ, ← w759329, hR, transpose_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact this
end w399838.C.w872037
