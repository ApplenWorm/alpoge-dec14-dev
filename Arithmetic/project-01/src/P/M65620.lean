import P.M45419

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194

namespace w269796

theorem w794514 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : v506607 N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

theorem w457266 (k : Type) [Field k] [Algebra k ℂ] : CharZero k :=
  (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance

theorem w531096 (w849866 : w508468) (w627014 : w611878)
    (w740395 : w095043) (w645112 : v405209) (w622394 : w644955)
    (k : Type) [Field k] [Algebra k ℂ] (V : w475708 k) (n g : ℕ)
    (G : MvPolynomial (Fin (V.M + 1)) k) (hn : 0 < n) (w592256 : w502629 k V.v777681 n)
    (hG : G.IsHomogeneous g) (w148780 : G ∉ V.ideal)
    (w422377 : ∀ (Y : v827334 k V.v777681) (C : Cone (Y.M + 1) n) (e e' : ℕ)
      (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      w161815 {y : v506607 (V.M + 1) | V.w884527 y} → 0 < e →
      (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
      (∀ y ∈ C.w715738, (fun i => aeval y (a i)) ∈ insert 0 {y : v506607 (V.M + 1) | V.w884527 y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l) →
      ∀ y ∈ C.w715738, aeval y h ≠ 0 → aeval (fun i => aeval y (a i)) G ≠ 0 →
        ∃ D, ∀ᶠ x in nhds y, C.w292626 x D) :
    w612203 k V.v777681 n := by
  have := w457266 k
  obtain ⟨Y₀⟩ := w849866 k V
  obtain ⟨Y, hY⟩ := w627014 k V.v777681 ⟨Y₀⟩
  obtain ⟨C, hC⟩ := w740395 k V.v777681 n Y w592256 hY
  obtain ⟨hclosed, e, e', a, b, h, he, hb, ha, w713276, w557215⟩ := w645112 k V Y C.w715738 G g hC hG w148780
  refine w622394 k V.v777681 n Y C (h * aeval a G) hn w592256 hC w713276 ?_
  intro y hy hy0
  rw [map_mul] at hy0
  have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
  have w312585 : aeval (fun i => aeval y (a i)) G ≠ 0 := by
    have := right_ne_zero_of_mul hy0
    rwa [aeval_eq_bind₁, aeval_bind₁] at this
  exact w422377 Y C e e' a b h hclosed he hb ha w557215 y hy hh w312585

end w269796

open w269796 in
theorem w012610 : w356797 := by
  intro w849866 w627014 w740395 w645112 w422377 w622394 k _ _ V n hn w592256 w194282
  refine w531096 w849866 w627014 w740395 w645112 w622394 k V n 0 1 hn w592256
    (isHomogeneous_one _ _) (Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_iff_one _).mpr) ?_
  intro Y C e _ a b h hclosed he hb _ w557215 y hy hh _
  refine w422377 (Y.M + 1) n (V.M + 1) e C {y : v506607 (V.M + 1) | V.w884527 y}
    (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed w194282 he (fun i => (hb i).map _) ?_ y hy ?_
  · intro z hz
    simp only [w794514]
    exact w557215 z hz
  · rwa [w794514]

open w269796 in
theorem w000685 : w078455 := by
  intro w849866 w627014 w740395 w645112 w422377 w622394 k _ _ V n e G hn w592256 hG w148780 hMod
  refine w531096 w849866 w627014 w740395 w645112 w622394 k V n e G hn w592256 hG w148780 ?_
  intro Y C e₁ e₂ a b h hclosed he hb ha w557215 y hy hh w312585
  refine w422377 (Y.M + 1) n (V.M + 1) e₁ e₂ C {y : v506607 (V.M + 1) | V.w884527 y}
    {z | aeval z G = 0} (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed hMod he (fun i => (hb i).map _) (fun i => (ha i).map _) ?_ y hy
    ?_ ?_
  · intro z hz
    simp only [w794514]
    exact w557215 z hz
  · rwa [w794514]
  · simpa only [w794514, Set.mem_ofPred_eq] using w312585

end w439130.w772194
