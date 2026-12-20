import Five.E46.Data

namespace Five.E46
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

private theorem pass30_1 : Range w3 w0 1 501 :=
  oneRange _ _ 1 500 (by decide +kernel)

private theorem pass30_501 : Range w3 w0 501 1001 :=
  oneRange _ _ 501 500 (by decide +kernel)

private theorem pass30_1001 : Range w3 w0 1001 1501 :=
  oneRange _ _ 1001 500 (by decide +kernel)

private theorem pass30_1501 : Range w3 w0 1501 2001 :=
  oneRange _ _ 1501 500 (by decide +kernel)

private theorem pass30_2001 : Range w3 w0 2001 2501 :=
  oneRange _ _ 2001 500 (by decide +kernel)

private theorem pass30_2501 : Range w3 w0 2501 3001 :=
  oneRange _ _ 2501 500 (by decide +kernel)

private theorem pass30_3001 : Range w3 w0 3001 3501 :=
  oneRange _ _ 3001 500 (by decide +kernel)

private theorem pass30_3501 : Range w3 w0 3501 4001 :=
  oneRange _ _ 3501 500 (by decide +kernel)

private theorem pass30_4001 : Range w3 w0 4001 4501 :=
  oneRange _ _ 4001 500 (by decide +kernel)

private theorem pass30_4501 : Range w3 w0 4501 5001 :=
  oneRange _ _ 4501 500 (by decide +kernel)

private theorem pass30_5001 : Range w3 w0 5001 5501 :=
  oneRange _ _ 5001 500 (by decide +kernel)

private theorem pass30_5501 : Range w3 w0 5501 6001 :=
  oneRange _ _ 5501 500 (by decide +kernel)

private theorem pass30_6001 : Range w3 w0 6001 6501 :=
  oneRange _ _ 6001 500 (by decide +kernel)

private theorem pass30_6501 : Range w3 w0 6501 7001 :=
  oneRange _ _ 6501 500 (by decide +kernel)

private theorem pass30_7001 : Range w3 w0 7001 7501 :=
  oneRange _ _ 7001 500 (by decide +kernel)

private theorem pass30_7501 : Range w3 w0 7501 8001 :=
  oneRange _ _ 7501 500 (by decide +kernel)

private theorem pass30_8001 : Range w3 w0 8001 8501 :=
  oneRange _ _ 8001 500 (by decide +kernel)

private theorem pass30_8501 : Range w3 w0 8501 9001 :=
  oneRange _ _ 8501 500 (by decide +kernel)

private theorem pass30_9001 : Range w3 w0 9001 9501 :=
  oneRange _ _ 9001 500 (by decide +kernel)

private theorem pass30_9501 : Range w3 w0 9501 10001 :=
  oneRange _ _ 9501 500 (by decide +kernel)

private theorem pass30_10001 : Range w3 w0 10001 10501 :=
  oneRange _ _ 10001 500 (by decide +kernel)

private theorem pass30_10501 : Range w3 w0 10501 11001 :=
  oneRange _ _ 10501 500 (by decide +kernel)

private theorem pass30_11001 : Range w3 w0 11001 11440 :=
  oneRange _ _ 11001 439 (by decide +kernel)

theorem safe30 : Range w3 w0 1 11440 :=
  (merge (merge (merge (merge pass30_1 pass30_501) (merge pass30_1001 (merge pass30_1501 pass30_2001))) (merge (merge pass30_2501 (merge pass30_3001 pass30_3501)) (merge pass30_4001 (merge pass30_4501 pass30_5001)))) (merge (merge (merge pass30_5501 (merge pass30_6001 pass30_6501)) (merge pass30_7001 (merge pass30_7501 pass30_8001))) (merge (merge pass30_8501 (merge pass30_9001 pass30_9501)) (merge pass30_10001 (merge pass30_10501 pass30_11001)))))

end Five.E46
