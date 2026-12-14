import P.M39371
import P.M37035
import P.M70824
import P.M94025
import P.M62403

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial Module w439130.V w439130.V.w618655 w374723


section
variable {n : ℕ}

private theorem w298764 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, ⟨hB.1.trans h, hB.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w264834 {g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : g ≤ g')
    (hz : w678714 g z) : w678714 g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => w298764 h (hw l), hgen⟩

private theorem w245576 {X : w523590 n} {r g g' : ℕ} {e : Fin r → X.K} (h : g ≤ g') (he : X.w889322 g e) :
    X.w889322 g' e := ⟨he.1.trans h, fun i => w298764 h (he.2 i)⟩

private theorem w517709 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : f (aeval v P) = aeval (f ∘ v) P := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem w149086 {A C : Type} [Field A] [Field C] [CharZero C] (f : A →+* C)
    {K : IntermediateField ℚ C} (h : Set.range f = (K : Set C)) {y : C} (hy : y ∈ K) : ∃ b, f b = y := by
  have : y ∈ Set.range f := by rw [h]; exact hy
  exact this

private theorem w398365 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h := hG.2 b
  have : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)
  omega

private theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (w398365 hG b).trans (ih (G b))

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j b : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact w016201 hG d _

end


theorem w437172 : w231483 := by
  intro w419093 w335322 w298248 G G' w922230 w277716 hSub w381350 w201916 s n Q X x w080602 w092569 w743911
  have hG := w922230.1
  obtain ⟨hQs, w935465, w285604, w845738⟩ := id w743911
  obtain ⟨w462405, -, -, ⟨p₀, hp₀, hx₀⟩, hτ⟩ := id w285604
  have hxF : X.w889322 s x := (w845738 _ (w080602.point X.K x w462405).1).1
  have w547309 : 0 < Q.W := w080602.weights.1
  have hWs : Q.W ≤ s := by have := hQs.1; omega
  have w679712 : Q.N + 1 ≤ s := by have := hQs.1; omega
  have hns : n ≤ s := w935465.2.1
  obtain ⟨i, F, hi, hF0, w752645, w465216⟩ := w298248 Q n s (s * ((n + 5) * Q.E + 1)) X x w080602 w092569 w285604
  obtain ⟨w646646, he0, w262441, w703739, w883783, hsum⟩ := w412614.w176750 hG (i := i) hQs hns hi w547309
  set M := (s * ((n + 5) * Q.E + 1) * Q.v538031 s + (n + 5) * Q.E + 1) * Q.W with hM
  set e := (s * ((n + 5) * Q.E + 1) * Q.v538031 s + i) * Q.W with he
  set s₁ := G^[10] s with hs₁
  have w391614 : ∀ k ≤ 10, G^[k] s ≤ s₁ := fun k hk => w496146 hG hk
  have w194551 : Q.pow x p₀ = 1 := by simp [System.pow, hp₀, hx₀]
  let K₀ : IntermediateField ℚ X.K := ⨅ a : {a : X.K // a ≠ 0}, gen (Q.v563462 (a : X.K)⁻¹ x)
  have w976164 : ∀ y, (∀ a : X.K, a ≠ 0 → y ∈ gen (Q.v563462 a⁻¹ x)) → y ∈ K₀ := fun y hy => by
    show y ∈ (K₀ : Set X.K)
    rw [IntermediateField.coe_iInf]
    exact Set.mem_iInter.2 fun a => hy a a.2
  have w812405 : ∀ y ∈ K₀, ∀ a : X.K, a ≠ 0 → y ∈ gen (Q.v563462 a⁻¹ x) := fun y hy a ha => by
    have : y ∈ (K₀ : Set X.K) := hy
    rw [IntermediateField.coe_iInf] at this
    exact Set.mem_iInter.1 this ⟨a, ha⟩
  have w109414 : ∀ a : X.K, a ≠ 0 → ∀ p k, Q.pow x p * a ^ (k * Q.W) ∈ gen (Q.v563462 a⁻¹ x) :=
    fun a ha p k => w427638.w767032 w335322 w080602 w462405 hp₀ hx₀ ha p k
  have w506173 : ∀ p, Q.pow x p ∈ K₀ := fun p => w976164 _ fun a ha => by
    simpa using w109414 a ha p 0
  have w691730 : ∀ l, X.τ l ∈ K₀ := fun l => by
    obtain ⟨p, hp⟩ := hτ l; rw [← hp]; exact w506173 p
  obtain ⟨B, ιB, w190944, w816854⟩ := (w419093 n X).2 K₀ w691730
  choose w201393 w310462 using fun p => w149086 ιB w816854 (w506173 p)
  obtain ⟨w920562, w768197⟩ := w149086 ιB w816854 (w976164 F fun a ha => w752645 a ha)
  have w703352 : ∀ g b, w854558 g B.τ b ↔ w854558 g X.τ (ιB b) := fun g b =>
    (((w419093 n X).1 B ιB w190944).2.2.1 g b).symm
  have w409383 : ∀ p, w854558 (G s) X.τ (Q.pow x p) := w184492.w934832 w277716 hWs hxF.2
  have haS : ∀ a, w854558 s X.τ a → ∀ p, w854558 s₁ X.τ (Q.pow x p * a ^ e) := fun a ha p =>
    w298764 w883783 (w184492.w256413 w277716 hWs hxF.2 ha p e)
  let w864640 : Set (w289150 B) := {C | w678714 s₁ C.Y.τ ∧ C.Y.w889322 s₁ C.t ∧ w854558 s₁ C.Y.τ C.a ∧ C.a ≠ 0 ∧
    ∀ i, C.Y.w611105 C.t M (C.a * C.ι (w201393 i * w920562))}
  let w363540 : Set (w289150 B) := {C | C ∈ w864640 ∧ ∀ i, C.Y.w455119 C.t M (C.a * C.ι (w201393 i * w920562))}
  have w383879 : ∀ p a (r : ℕ) (t : Fin r → X.K), Q.pow x p ≠ 0 → a ≠ 0 → w854558 s X.τ a →
      X.w889322 (G s) t → (∀ O, w032380 O t → Q.w098372 x O a) →
      (⟨X, ιB, w190944, r, t, Q.pow x p * a ^ e⟩ : w289150 B) ∈ w864640 := by
    intro p a r t hp ha w994966 ht w893953
    refine ⟨w264834 (w391614 0 (by norm_num)) w935465, w245576 (w391614 1 (by norm_num)) ht, haS a w994966 p,
      mul_ne_zero hp (pow_ne_zero _ ha), fun i' O hO hc => ?_⟩
    obtain ⟨u, hu⟩ := (w465216 p i').1 O a ha hO (w893953 O hc)
    refine ⟨u, ?_⟩
    have : Q.pow x p * a ^ e * ιB (w201393 i' * w920562) =
        Q.pow x p * Q.pow x i' * a ^ ((s * ((n + 5) * Q.E + 1) * Q.v538031 s + i) * Q.W) * F := by
      rw [map_mul, w310462, w768197]; ring
    show X.Le O M _ u
    rw [this]; exact hu

  have w486639 : ∀ p a (z : Fin Q.r × (Fin Q.N → X.K)) l, Q.pow x p ≠ 0 → a ≠ 0 → w854558 s X.τ a →
      z ∈ Q.w382262 x → aeval (Q.v563462 a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : w523590 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (κ : B.K →+* Y.K) (hκ : κ ∘ B.τ = Y.τ) (w959806 : Y.K),
        Q.w028488 ι x a z l x' z' ∧ gen (Fin.append x' z') = ⊤ ∧ (∀ b, ι (κ b) = ιB b) ∧
        ι w959806 = Q.pow x p * a ^ e ∧
        (⟨Y, κ, hκ, Q.N + 1, Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z', w959806⟩ : w289150 B) ∈ w363540 := by
    intro p a z l hp ha w994966 hz hδ
    have hsub : ∀ y ∈ gen (Q.v563462 a⁻¹ x), y ∈ gen (Fin.append (Q.v563462 a⁻¹ x) (Q.v563462 a⁻¹ z.2)) := by
      intro y hy
      refine IntermediateField.adjoin.mono _ _ _ ?_ hy
      rintro _ ⟨q, rfl⟩
      exact ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩
    have hτ₁ : ∀ l, X.τ l ∈ gen (Fin.append (Q.v563462 a⁻¹ x) (Q.v563462 a⁻¹ z.2)) := fun l =>
      hsub _ (w812405 _ (w691730 l) a ha)
    obtain ⟨Y, ι, w615822, w939600⟩ := (w419093 n X).2 _ hτ₁
    have w328577 : ∀ q, ∃ b, ι b = Q.v563462 a⁻¹ x q := fun q => w149086 ι w939600
      (IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩)
    have w259483 : ∀ q, ∃ b, ι b = Q.v563462 a⁻¹ z.2 q := fun q => w149086 ι w939600
      (IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ q, Fin.append_right _ _ q⟩)
    choose x' hx' using w328577
    choose z' hz' using w259483
    obtain ⟨w959806, w956776⟩ := w149086 ι w939600 (hsub _ (w109414 a ha p (s * ((n + 5) * Q.E + 1) * Q.v538031 s + i)))
    obtain ⟨κ, w249735⟩ := w427638.w851565 ιB ι (by
      rintro _ ⟨b, rfl⟩
      have : ιB b ∈ K₀ := by
        have : ιB b ∈ Set.range ιB := ⟨b, rfl⟩
        rw [w816854] at this; exact this
      rw [w939600]; exact hsub _ (w812405 _ this a ha))
    have hκ : κ ∘ B.τ = Y.τ := funext fun l => ι.injective (by
      rw [Function.comp_apply, w249735]
      exact (congrFun w190944 l).trans (congrFun w615822 l).symm)
    have w143508 : ι ∘ x' = Q.v563462 a⁻¹ x := funext hx'
    have w238210 : ι ∘ z' = Q.v563462 a⁻¹ z.2 := funext hz'
    have w472162 : ι (aeval z' (Q.δ z.1 l)) = aeval (Q.v563462 a⁻¹ z.2) (Q.δ z.1 l) := by
      rw [w517709, w238210]
    have w926297 : Q.w028488 ι x a z l x' z' := ⟨w615822, ha, hz, w143508, w238210, fun h => hδ (by rw [← w472162, h, map_zero])⟩
    have hTY : ∀ g b, w854558 g Y.τ b ↔ w854558 g X.τ (ι b) := fun g b =>
      (((w419093 n X).1 Y ι w615822).2.2.1 g b).symm
    obtain ⟨w055033, w386953⟩ := w184492.w372017 hG w277716 w080602 hQs (w845738 z hz).1.2 w994966
    have hreg : ∀ i', Y.w455119 (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') M (w959806 * κ (w201393 i' * w920562)) := by
      intro i'
      refine (w465216 p i').2 Y ι a z l x' z' _ w926297 ?_
      rw [map_mul, w956776, w249735, map_mul, w310462, w768197, he]
      ring
    refine ⟨Y, ι, x', z', κ, hκ, w959806, w926297, w427638.w348903 ι _ _ x' z' w939600 w143508 w238210, w249735, w956776, ⟨?_, ?_, ?_, ?_, ?_⟩, hreg⟩
    · exact w264834 (w391614 1 (by norm_num)) (hSub s n Y X ι w615822 w935465)
    · refine ⟨w679712.trans (w391614 0 (by norm_num)), fun q => ?_⟩
      dsimp only
      refine Fin.cases ?_ (fun q => ?_) q
      · rw [Fin.cons_zero, hTY, map_inv₀, w472162]
        exact w298764 (w391614 4 (by norm_num)) (w386953 _ _)
      · rw [Fin.cons_succ, hTY, hz' q]
        exact w298764 (w391614 4 (by norm_num)) (w055033 q)
    · rw [hTY, w956776]; exact haS a w994966 p
    · intro h
      exact mul_ne_zero hp (pow_ne_zero e ha) (by rw [← w956776]; exact (congrArg ι (show w959806 = 0 from h)).trans (map_zero ι))
    · intro i' O hO hc
      obtain ⟨u, -, hu⟩ := hreg i' O hO hc
      exact ⟨u, hu⟩

  have w313712 : w854558 s X.τ 1 := hx₀ ▸ hxF.2 p₀
  obtain ⟨l₀, hl₀⟩ := w462405.2
  have w052054 : Q.v563462 (1 : X.K)⁻¹ x = x := funext fun q => by simp [System.v563462]
  have w713276 : w363540.Nonempty := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩ := w486639 p₀ 1 (Q.base, x) l₀ (by rw [w194551]; exact one_ne_zero)
      one_ne_zero w313712 (w080602.point X.K x w462405).1 (by rw [w052054]; exact hl₀)
    exact ⟨_, hC⟩
  let P : v894449 n :=
    { B := B, N := Q.N, y := w201393, m := M, log := w864640, reg := w363540
      one := ⟨p₀, ιB.injective (by rw [w310462, w194551, map_one])⟩
      basis := fun l => by
        obtain ⟨p, hp⟩ := hτ l
        exact ⟨p, ιB.injective (by rw [w310462, hp]; exact (congrFun w190944 l).symm)⟩
      sub := fun C hC => hC.1
      nonempty := w713276
      ne := fun C hC => hC.2.2.2.1
      cover := fun O hO => by
        obtain ⟨O', w494166⟩ := ((w419093 n X).1 B ιB w190944).2.2.2 O
        obtain ⟨a, r, c, ha0, w994966, -, w414493, w573381, w893953, -⟩ :=
          w381350 s n Q X x O'.ValueGroup (fun y => O'.valuation y) w080602 w743911
        refine ⟨_, w383879 p₀ a r _ (by rw [w194551]; exact one_ne_zero) ha0 w994966 w414493 w893953, O', ⟨fun q => ?_, fun k => ?_⟩, w494166⟩
        · have : ((q : B.K)) ∈ O.comap (RingHom.id _) := hO q
          rw [← w494166] at this
          simpa using this
        · show a / c k ∈ O'
          rw [← O'.valuation_le_one_iff, map_div₀]
          have hc : O'.valuation (c k) ≠ 0 := (Valuation.ne_zero_iff _).2 (w573381 k).1
          exact (div_le_one₀ (zero_lt_iff.2 hc)).2 (w573381 k).2 }
  have w001254 : P.v074912 s₁ := ⟨w264834 (w391614 1 (by norm_num)) (hSub s n B X ιB w190944 w935465),
    ⟨(Nat.le_succ _).trans (w679712.trans (w391614 0 (by norm_num))),
      fun p => (w703352 _ _).2 (by rw [w310462]; exact w298764 (w391614 1 (by norm_num)) (w409383 p))⟩,
    w703739, fun C hC => ⟨hC.1, hC.2.1, hC.2.2.1⟩⟩
  have w302226 : w920562 ≠ 0 := fun h => hF0 (by rw [← w768197, h, map_zero])
  have w691987 : ∀ k, P.w869807 1 (P.y k * w920562) := fun k =>
    ⟨fun C hC => by simpa only [mul_one, pow_one] using hC.2.2.2.2 k,
      fun C hC => by simpa only [mul_one, pow_one] using hC.2 k⟩
  obtain ⟨L, F', w262360, w642148, w196744, w635642, w873368⟩ := w201916 s₁ n P w920562 w001254 w302226 w691987
  have w624923 : L ≤ G^[11] s := by
    have : G^[11] s = G s₁ := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact w642148
  refine ⟨M * L, e * L, L, ιB F', Nat.mul_pos w646646 w262360, Nat.mul_pos he0 w262360, w262360, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsum L w624923).trans ((w496146 hG (by norm_num : 14 ≤ 99)).trans (w922230.2 s))
  · calc s * (M * L) = s * M * L := by ring
      _ ≤ (s + 1) * e * L := Nat.mul_le_mul_right _ w262441
      _ = (s + 1) * (e * L) := by ring
  · exact fun h => w196744 (ιB.injective (by rw [h, map_zero]))
  · refine w298764 ?_ ((w703352 _ _).1 w635642)
    have : G s₁ = G^[11] s := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact (w496146 hG (by norm_num : 11 ≤ 99)).trans (w922230.2 s)
  · intro p a ha hp w994966
    refine ⟨fun r t ht w893953 => ?_, fun z hz l hδ => ?_⟩
    · have hC := w383879 p a r t hp ha w994966 (w245576 (w398365 hG s) ht) w893953
      have h := w873368.1 _ hC
      have : (Q.pow x p * a ^ e) ^ L * ιB F' = Q.pow x p ^ L * a ^ (e * L) * ιB F' := by ring
      rw [← this]; exact h
    · obtain ⟨Y, ι, x', z', κ, hκ, w959806, w926297, hgen, w249735, w956776, hC⟩ := w486639 p a z l hp ha w994966 hz hδ
      refine ⟨Y, ι, x', z', w959806 ^ L * κ F', w926297, hgen, ?_, w873368.2 _ hC⟩
      rw [map_mul, map_pow, w956776, w249735]; ring

end w439130.w705092.Cone
