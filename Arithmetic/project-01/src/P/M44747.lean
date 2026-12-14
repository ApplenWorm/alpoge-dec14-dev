import P.M20782
import P.M69144
set_option autoImplicit false

theorem w675311.w375507 : w675311.w566127 → w675311.w587113 → w675311.w984768 → w675311.w196174 := by
  intro w537204 fl w590779 s N n d a b p c θ k A _ _ _ _ _ δ F g m mu f f'
  funext φ
  refine congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.det.re) (w675311.w311857.w455305 fun v => ?_)
  obtain ⟨r, Φ, w575353, rfl, h⟩ := fl p k A δ φ v
  obtain ⟨u, w⟩ := w590779 s N n d a b 1 k A F _ Φ f Metric.isOpen_ball fun x => (h x).1
  obtain ⟨u', w'⟩ := w590779 s N n d a b 1 k A _ _ Φ f' Metric.isOpen_ball fun x => (h x).1
  have q := m.invariant 1 _ _ _ (fun y => g.val.map (Φ y : A →+* ℂ)) u u' (fun i j => (h (g.val i j)).1)
    (fun y _ => ⟨w675311.w311857.v409239 _ g, w675311.w311857.v990159 (Φ y : A →+* ℂ) g (((w537204.w553143 s N d).2 A F mu).2.1 g)⟩) 0 (Metric.mem_ball_self w575353) fun _ => 1
  rw [w675311.w456816, w675311.w456816, w p δ v 0 _ fun x => (h x).2, w' p δ v 0 _ fun x => (h x).2, map_sum, map_sum] at q
  simp only [map_smul] at q
  exact q
